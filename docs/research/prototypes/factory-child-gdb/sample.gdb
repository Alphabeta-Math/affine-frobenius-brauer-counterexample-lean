set startup-with-shell off
set debuginfod enabled off
set pagination off
set confirm off
set print thread-events off
set print elements 20
handle SIGINT stop print nopass
python
import gdb, os, signal, threading, time
log_path = '/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/factory-child-gdb/gdb.log'
pid_note = '/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/factory-child-gdb/inferior-pid.txt'
sample_note = '/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/factory-child-gdb/sample-reason.txt'

def record_inferior(event):
    pid = gdb.selected_inferior().pid
    if pid:
        with open(pid_note, "w") as stream:
            stream.write(str(pid)+"\n")
gdb.events.new_thread.connect(record_inferior)

def stop_after_assignment():
    start = time.monotonic()
    cause = "deadline before concrete assignment marker"
    while time.monotonic()-start < 130:
        try:
            with open(log_path, "r", errors="replace") as stream:
                if "FACTORY_STAGE concrete goal assigned" in stream.read():
                    cause = "concrete goal assigned marker observed"
                    break
        except FileNotFoundError:
            pass
        time.sleep(0.2)
    with open(sample_note, "w") as stream:
        stream.write(cause+"\n")
    os.kill(os.getpid(), signal.SIGINT)
threading.Thread(target=stop_after_assignment, daemon=True).start()
end
run
python
import gdb, os
inferior = gdb.selected_inferior()
if inferior.pid:
    print("DIAGNOSTIC inferior PID", inferior.pid)
    gdb.execute("info threads")
    records=[]
    for thread in inferior.threads():
        lwp=thread.ptid[1] or thread.ptid[0]
        try:
            raw=open("/proc/%d/task/%d/stat"%(inferior.pid,lwp)).read()
            values=raw[raw.rindex(")")+2:].split()
            ticks=int(values[11])+int(values[12])
        except Exception:
            ticks=-1
        records.append((ticks,thread.num,thread))
    if records:
        ticks,num,thread=max(records,key=lambda x:x[0])
        print("DIAGNOSTIC highest-CPU worker thread",num,"ticks",ticks)
        thread.switch()
        gdb.execute("bt 20")
    gdb.execute("thread apply all bt 20")
    gdb.execute("kill")
else:
    print("DIAGNOSTIC inferior already exited before requested sample")
end
quit
