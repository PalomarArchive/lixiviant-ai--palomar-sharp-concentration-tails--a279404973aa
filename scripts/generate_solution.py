"""Use every explicit and implicit local argument from the challenge binder list."""
from pathlib import Path
import re, json
root = Path(__file__).resolve().parents[1]
src = (root/'Challenge.lean').read_text(encoding='utf8')
names = []
def fill(m):
    text, name, args = m[1], m[2], m[3].lstrip()
    names.append('ReactionNetworks.Tails.'+name)
    params = []
    while args[0] in '([{':
        depth = 0
        for i,c in enumerate(args):
            depth += int(c in '([{')-int(c in ')]}')
            if not depth:
                break
        params += ['_'] if args.startswith('[') else args[1:i].split(':')[0].split()
        args = args[i+1:].lstrip()
    assert args[0]==':',args
    proof='  exact @SharpTailsProofs.'+name
    for p in params:
        proof+= ('\n    ' if len(proof.splitlines()[-1])+len(p)>96 else ' ')+p
    return text+proof
result=re.sub(r'^(theorem (\w+)(.*?)\:= by\n)  sorry',fill,src,flags=re.S|re.M)
result='module\n\npublic import SharpTails\n\n'+result[result.index('/-!'):]
assert 'sorry' not in result
(root/'Solution.lean').write_text(result,encoding='utf8',newline='\n')
cfg=dict(challenge_module='Challenge',solution_module='Solution',theorem_names=names,
         permitted_axioms=['propext','Quot.sound','Classical.choice'])
(root/'comparator.json').write_text(json.dumps(cfg,indent=2)+'\n',encoding='utf8',newline='\n')
