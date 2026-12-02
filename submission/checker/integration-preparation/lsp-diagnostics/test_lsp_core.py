import io
import unittest
from lsp_core import encode_message, read_message, utf16_position, offset_at_position, replace_unique_suffix


class ProtocolTests(unittest.TestCase):
    def test_framing_uses_utf8_byte_length(self):
        message = {'id': 2, 'result': '∀ α, α = α 🙂'}
        wire = encode_message(message)
        self.assertEqual(read_message(io.BytesIO(wire)), message)
        stream = io.BytesIO(wire + wire)
        self.assertEqual(read_message(stream), message)
        self.assertEqual(read_message(stream), message)
        self.assertIsNone(read_message(stream))

    def test_utf16_roundtrip_and_surrogate_rejection(self):
        text = 'π🙂\n∧é\n'
        for index in range(len(text) + 1):
            self.assertEqual(offset_at_position(text, utf16_position(text, index)), index)
        self.assertEqual(utf16_position(text, 2), {'line': 0, 'character': 3})
        with self.assertRaises(ValueError):
            offset_at_position(text, {'line': 0, 'character': 2})

    def test_suffix_replacement_preserves_prefix_and_has_range(self):
        prefix = 'import P\n-- 🙂 protected\n'
        text = prefix + 'exact (Eq.trans h₁ h₂)\n'
        changed, edit = replace_unique_suffix(text, prefix, 'exact (Eq.trans h₁ h₂)',
            'with_reducible exact (Eq.trans h₁ h₂)')
        self.assertTrue(changed.startswith(prefix))
        self.assertEqual(edit['range']['start'], {'line': 2, 'character': 0})
        with self.assertRaises(ValueError):
            replace_unique_suffix(text, prefix, 'import P', '')
        with self.assertRaises(ValueError):
            replace_unique_suffix(prefix + 'x x', prefix, 'x', 'y')
        with self.assertRaises(ValueError):
            replace_unique_suffix(text, prefix, 'exact', 'exact\r\n')


if __name__ == '__main__':
    unittest.main()
