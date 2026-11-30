"""Compress a saved audit for GitHub while keeping the original file."""
from pathlib import Path
import argparse
import gzip
import shutil

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('audit', type=Path)
    args = parser.parse_args()
    if args.audit.suffix.lower() != '.json':
        parser.error('Choose an audit JSON file.')
    output = args.audit.with_suffix('.json.gz')
    if output.exists():
        parser.error(f'{output} already exists; move or remove it before compressing again.')
    with args.audit.open('rb') as source, output.open('xb') as destination:
        with gzip.GzipFile(fileobj=destination, mode='wb', mtime=0) as compressed:
            shutil.copyfileobj(source, compressed)
    print(f'Ready to commit: {output} ({output.stat().st_size:,} bytes). Original kept.')
