"""Open a verified current local server, never a stale shared port."""
from pathlib import Path
import json,os,socket,webbrowser
from urllib.request import urlopen
from site_server import serve,LocalSite

def choose_server(root,ports=range(8765,8796)):
    root=Path(root).resolve();site=LocalSite(root)
    try:expected=site.audit_implementation()
    finally:site.close()
    first_free=None
    for port in ports:
        try:
            with socket.create_connection(('127.0.0.1',port),timeout=.12):pass
        except OSError:
            if first_free is None:first_free=port
            continue
        try:
            with urlopen(f'http://127.0.0.1:{port}/private/server-info.json',timeout=.5) as response:info=json.load(response)
            if os.path.normcase(info.get('root',''))==os.path.normcase(str(root)) and info.get('loaded_implementation')==expected:
                return port,True
        except (OSError,ValueError):pass
    if first_free is None:raise RuntimeError('No free local browser port was found.')
    return first_free,False

def main():
    root=Path(__file__).resolve().parent
    port,reuse=choose_server(root);address=f'http://127.0.0.1:{port}/'
    print('Project:',root,flush=True);print('Opening:',address,flush=True)
    if reuse:webbrowser.open(address);return
    print('Starting current server. Existing unrelated or older servers are left alone.',flush=True)
    serve(root,port,launch=True)

if __name__=='__main__':main()
