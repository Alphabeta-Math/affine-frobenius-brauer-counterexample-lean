"""Build an isolated registration draft from the exact accepted source definitions.

The generated main placeholder is only the official statement-registration form.
This script never writes native state, translations, proofs, or proof credit.
"""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
state = json.loads((ROOT / "state.json").read_text())
translations = state["translations"]
accepted_d = translations["DecoratedBrauerMatchingSet"]["type"]
rep_start = accepted_d.index("  let Representative")
rep_end = accepted_d.index("  let Cut", rep_start)
assert "InBand" not in accepted_d[rep_start:rep_end], "Wait for the native full-scope accepted D schema"
assert "∀ givenRepresentative" in accepted_d and "let withoutBubbles" in accepted_d
assert "let Fits" in accepted_d and "bubbles ≠ [] → InBand" in accepted_d
prefix = "_root_.OMA.S_arxiv_2403_09103."


def qualify(text):
    for name in ["SymmetricInvolutiveFrobeniusData", "AffineFrobeniusBrauerPresentation"]:
        text = text.replace("_root_." + name, prefix + name)
    return text


def polymorphic(text):
    text = text.replace("(K : Type*) (A : Type*)", "(K : Type u) (A : Type v)")
    text = text.replace("(JPlus JMinus : Type*)", "(JPlus : Type w) (JMinus : Type x)")
    return text


def definition(name):
    item = translations[name]
    return ("set_option maxHeartbeats 6000000 in\n"
            f"noncomputable def {name} : (\n{qualify(polymorphic(item['type']))}\n) :=\n"
            f"{qualify(item['value'])}\n\n")


header = """import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.W.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Finiteness.Defs

/-!
FULL-SCOPE ISOLATED STATEMENT-REGISTRATION DRAFT. NOT PROOF EVIDENCE.
The earlier band-restricted prototype is retained separately as historical evidence.
Original source: arXiv:2403.09103v2, Conjecture 4.4 and Definition 4.3.
The single main body placeholder is required by statement-registration policy.
It must never be imported as a proof supplier or counted as native proof credit.
All definitions below are complete Mathlib-only terms.
-/

namespace OMA.S_arxiv_2403_09103

universe u v w x

"""

linear = """def LinearOperations (K : Type u) :=
  Σ V : Type v, V × (V → V → V) × (K → V → V)

noncomputable def homOperations (K : Type u) (A : Type v)
    [Field K] [Ring A] [Algebra K A]
    (F : SymmetricInvolutiveFrobeniusData K A) (b : Nat × Nat) :=
  let apply := (AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let H := type_of% zero
  let add (x y : H) : H := apply (.inr (.inl (.inr (.inr (.inl b)))))
    (Fin.cases x (Fin.cases y (fun j => Fin.elim0 j)))
  let scale (c : K) (x : H) : H :=
    apply (.inr (.inl (.inr (.inl (b, c))))) (Fin.cases x (fun j => Fin.elim0 j))
  (⟨H, zero, add, scale⟩ : LinearOperations K)

def hasLinearStructure (K : Type u) [Field K] (H : LinearOperations.{u,v} K)
    (property : (additive : AddCommMonoid H.1) → @Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : AddCommMonoid H.1) (module : @Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module

def isBasis (K : Type u) [Field K] (H : LinearOperations.{u,v} K) (D : Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    LinearIndepOn K (id : H.1 → H.1) D ∧ Submodule.span K D = ⊤)

/-!
Conjecture44 is the universe-polymorphic family of original universal claims.
The source fixes one normal Brauer representative per matching. Here that
geometric choice is explicit input: a connected normal word for each matching.
A legal cut is required to place a nonempty chain, not to admit the input word.
Empty chains remain available for every representative. This is not a model
or a vanishing/basis assumption, and no normalization theorem is assumed.
-/
"""

decorated = qualify(polymorphic(translations["DecoratedBrauerMatchingSet"]["type"]))
split = "  Σ representative : (∀ m : Matching, Representative m),\n"
assert decorated.count(split) == 1
decorated_prefix = decorated.split(split)[0]
conjecture = ("set_option maxHeartbeats 6000000 in\n"
              "noncomputable def Conjecture44 : Prop :=\n" + decorated_prefix +
              "    isBasis K (homOperations K A F (r, s))\n"
              "      (Set.range (evaluate givenRepresentative))\n\n")

footer = """/-!
The registered main is explicitly the small-universe instance of the full
family. Its ordinary quantifiers still range over every field/algebra datum,
every full homogeneous pair of eigenbases, every boundary and every complete normal
source representative choice, without a global band restriction. A concrete Type-0 counterexample refutes this
instance without claiming a distinct every-universe transport theorem.
-/
theorem main : Conjecture44.{0,0,0,0} := by
  sorry

end OMA.S_arxiv_2403_09103
"""

text = (header + definition("SymmetricInvolutiveFrobeniusData") +
        definition("AffineFrobeniusBrauerPresentation") + linear + conjecture + footer)
path = HERE / "statements/arxiv-2403.09103.lean"
path.write_text(text)
(HERE / "accepted-endpoints-snapshot.json").write_text(
    json.dumps(translations, ensure_ascii=False, indent=2) + "\n")
(HERE / "data/catalog.json").write_text(json.dumps({
    "meta": {"upstreamCommit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53"},
    "problems": []
}, indent=2) + "\n")
(HERE / "data/extra.json").write_text(json.dumps({"problems": [{
    "id": "arxiv-2403.09103",
    "kind": "unformalized",
    "title": "Affine Frobenius Brauer Categories"
}]}, indent=2) + "\n")
print(path)
print("sha256", hashlib.sha256(path.read_bytes()).hexdigest())
