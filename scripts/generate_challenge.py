"""Extract the public statements and definitions from the proof sources."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
modules = "Network Glue Compensation JumpMass JumpIntensity JumpEvent JumpLift JumpConsequencesLaw FiniteTest JumpSharp JumpConsequences Late Normalize Flux Enclosure TailRatio Stationary".split()
SELECT = set("countStock factorialRow markedBetween jumpScale jumpRate jumpDest jumpExposure StoppedMassAction jumpCycles JumpLaw jumpHit jumpNonexplosive uniform_finite_test jump_sharp_crossing jump_consequences late_from_blocks adverse_law flux_crossing enclosure_upper enclosure_lower stationary_majorant flux_sharp_upper flux_sharp_lower".split())
header = """/-!
# Sharp concentration tails for weakly reversible stochastic reaction networks

How small is the probability of reaching count VR by H in a finite weakly reversible
mass-action network? Given bounded initial concentration, fixed positive rate intervals
and 0 < ζ < 1, Theorem 2.1 gives (1+H) exp(−(1−ζ) VR log R) as an upper bound for all
V ≥ 1, H ≥ 0 and sufficiently large R. Theorem 3.1 supplies a common test. We assume
stopped compensation identities. The late-window and cut estimates are conditional.
The matching lower exponent concerns a single stationary observation.
-/

@[expose] public section

noncomputable section

namespace ReactionNetworks.Tails

open Finset Real MeasureTheory
"""
def write(path, text):
    path.write_text('\n'.join(line.rstrip() for line in text.strip().splitlines())+'\n',
                    encoding='utf-8', newline='\n')

if __name__ == '__main__':
    defs, thms, imports = [], [], set()
    library = sorted(p.stem for p in (root/'SharpTails').glob('*.lean'))
    imports = {'public import Mathlib.'+m for m in [
        'MeasureTheory.Integral.IntervalIntegral.Basic', 'MeasureTheory.Measure.Typeclasses.Probability',
        'Analysis.SpecialFunctions.Log.Basic','Data.Nat.Factorial.Basic','Algebra.Order.Floor.Ring',
        'Topology.Algebra.InfiniteSum.Real']}
    for m in modules:
        src = (root/'SharpTails'/f'{m}.lean').read_text(encoding='utf8')
        for match in re.finditer(r'^/--(?:(?!-/).)*?-/\s*\n(def|theorem) (\w+)',src,re.M|re.S):
            if match[2] not in SELECT: continue
            start = match.start()
            if match[1]=='def':
                defs.append(src[start:src.index('\n\n',match.end())].strip())
            else:
                end = src.index(':= by\n',match.end())+5
                thms.append(src[start:end].replace('π','π₀')+'\n  sorry')
    assert len(defs)+len(thms)==len(SELECT)
    write(root/'SharpTails.lean','module\n\n'+'\n'.join('public import SharpTails.'+m for m in library))
    write(root/'Challenge.lean','module\n\n'+'\n'.join(sorted(imports))+'\n\n'+header+
          '\n'+'\n\n'.join(defs+thms)+'\n\nend ReactionNetworks.Tails\nend')
    print(len(defs),'definitions and',len(thms),'theorems')
