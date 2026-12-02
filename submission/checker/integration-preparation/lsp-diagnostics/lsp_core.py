"""Dependency-free framing and UTF-16 range handling for one Lean document."""
import json


def encode_message(message):
    payload = json.dumps(message, ensure_ascii=False, separators=(',', ':')).encode('utf-8')
    return ('Content-Length: ' + str(len(payload)) + '\r\n\r\n').encode('ascii') + payload


def read_message(stream):
    headers = {}
    while True:
        line = stream.readline()
        if not line:
            return None
        if line in (b'\r\n', b'\n'):
            break
        name, separator, value = line.decode('ascii').partition(':')
        if not separator:
            raise ValueError('non-LSP stdout header: ' + repr(line[:120]))
        headers[name.lower().strip()] = value.strip()
    length = int(headers['content-length'])
    if not 0 <= length <= 64 * 1024 * 1024:
        raise ValueError('invalid LSP payload length')
    payload = bytearray()
    while len(payload) < length:
        chunk = stream.read(length - len(payload))
        if not chunk:
            raise EOFError('truncated LSP payload')
        payload.extend(chunk)
    return json.loads(payload)


def utf16_position(text, offset):
    if not 0 <= offset <= len(text):
        raise ValueError('offset outside text')
    line = text.count('\n', 0, offset)
    line_start = text.rfind('\n', 0, offset) + 1
    character = len(text[line_start:offset].encode('utf-16-le')) // 2
    return {'line': line, 'character': character}


def offset_at_position(text, position):
    line, character = position['line'], position['character']
    if line < 0 or character < 0:
        raise ValueError('negative LSP position')
    lines = text.split('\n')
    if line >= len(lines):
        raise ValueError('line outside text')
    target = lines[line]
    units = 0
    for index, char in enumerate(target):
        if units == character:
            return sum(len(value) + 1 for value in lines[:line]) + index
        units += len(char.encode('utf-16-le')) // 2
        if units > character:
            raise ValueError('position splits a UTF-16 surrogate pair')
    if units == character:
        return sum(len(value) + 1 for value in lines[:line]) + len(target)
    raise ValueError('character outside line')


def replace_unique_suffix(text, protected_prefix, old, new):
    if not text.startswith(protected_prefix):
        raise ValueError('protected prefix changed')
    if not old:
        raise ValueError('empty old text is forbidden')
    if '\r' in new:
        raise ValueError('edits must use LF line endings, matching the Lean worker')
    suffix = text[len(protected_prefix):]
    if suffix.count(old) != 1:
        raise ValueError('old text must occur exactly once after the protected prefix')
    start = len(protected_prefix) + suffix.index(old)
    stop = start + len(old)
    result = text[:start] + new + text[stop:]
    if not result.startswith(protected_prefix):
        raise ValueError('edit changes protected prefix')
    change = {'range': {'start': utf16_position(text, start), 'end': utf16_position(text, stop)},
              'text': new}
    assert offset_at_position(text, change['range']['start']) == start
    assert offset_at_position(text, change['range']['end']) == stop
    return result, change
