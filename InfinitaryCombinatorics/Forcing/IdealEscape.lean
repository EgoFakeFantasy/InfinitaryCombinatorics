import InfinitaryCombinatorics.Forcing.MadMillerUnbounded
import InfinitaryCombinatorics.Forcing.IdealNames
import InfinitaryCombinatorics.MAD.Katetov
import InfinitaryCombinatorics.Forcing.Reading

/-!
# Local destruction on a countable base and its Katětov monotonicity

The Boolean condition is kept throughout. We do not assume that the
name is infinite outside it. For a set on an arbitrary carrier we ask
for a hit off each old small set and for dense finite exceptions on it.
Compare Chodounský–Guzmán, APAL 172 (2021), Lemma 8(2).
On ℕ, for an admissible ideal this is exactly the original destruction
test. This is the reduction direction of the destruction arguments in
Brendle, Guzmán, Hrušák and Raghavan, arXiv:2206.14936, Proposition 30.
-/
namespace InfinitaryCombinatorics.Forcing.IdealEscape
open Set SetIdeal

variable {B X Y : Type} [CompleteBooleanAlgebra B] {p : B}
  {I : SetIdeal X} {J : SetIdeal Y}

/-- Every old small set is avoided at some point, and hit only finitely
often. Quantifiers for both assertions range over refinements of p. -/
def Witness (I : SetIdeal X) (p : B) (w : X → B) : Prop :=
  ∀ a : Set X, I.Small (· ∈ a) →
    (∀ q ≤ p, q ≠ ⊥ → ∃ x ∉ a, q ⊓ w x ≠ ⊥) ∧
    (∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ ∃ u : Set X, u.Finite ∧
      ∀ x ∈ a, x ∉ u → r ⊓ w x = ⊥)

def Destroyed (I : SetIdeal X) (p : B) : Prop := ∃ w : X → B, Witness I p w

/-- The ground map need not be finite-to-one. Infinitude in the target
is guaranteed by avoidance of the *preimage* of every small set. -/
theorem Destroyed.of_katetov (h : Destroyed J p) (red : Katetov I J) :
    Destroyed I p := by
  obtain ⟨f,hf⟩ := red
  obtain ⟨w,hw⟩ := h
  refine ⟨fun x => ⨆ y, ⨆ _ : f y = x, w y,fun a ha => ?_⟩
  obtain ⟨hit,fin⟩ := hw _ (hf _ ha)
  constructor
  · intro q qp pos
    obtain ⟨y,hy,hq⟩ := hit q qp pos
    exact ⟨f y,hy,fun e => hq (bot_unique ((inf_le_inf_left q
      (le_iSup_of_le y (le_iSup (fun _ : f y = f y => w y) rfl))).trans_eq e))⟩
  intro q qp pos
  obtain ⟨r,rq,nz,u,hu,out⟩ := fin q qp pos
  refine ⟨r,rq,nz,f '' u,hu.image f,fun x hx h' => ?_⟩
  by_contra e
  obtain ⟨y,he⟩ := positive_inf_join e
  obtain ⟨eq,hv⟩ := positive_inf_join he
  exact hv (out y (show f y ∈ a from eq.symm ▸ hx) (fun hu => h' ⟨y,hu,eq⟩))

/-- Only dense decisions are required, not a single uniform bound
on the number or size of the exceptions. -/
theorem le_of_dense {b : B}
    (h : ∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ r ≤ b) : p ≤ b := by
  rw [← compl_compl b,le_compl_iff_disjoint_right,disjoint_iff]
  by_contra nz
  obtain ⟨r,rq,rn,rb⟩ := h _ inf_le_left nz
  exact rn (bot_unique ((le_inf rb (rq.trans inf_le_right)).trans_eq inf_compl_eq_bot))

theorem witness_iff {K : SetIdeal ℕ} (adm : Admissible K) (v : ℕ → B) :
    Witness K p v ↔ p ≤ infiniteValue v ∧
      ∀ a : Set ℕ, K.Small (· ∈ a) → p ≤ finiteOn v a := by
  constructor
  · intro h
    refine ⟨le_iInf fun k => le_of_dense fun q qp pos => ?_,fun a ha =>
      le_of_dense fun q qp pos => ?_⟩
    · obtain ⟨n,hn,e⟩ := (h _ (adm.finite_small (finite_lt_nat k))).1 q qp pos
      exact ⟨_,inf_le_left,e,le_iSup_of_le n
        (le_iSup_of_le (le_of_not_gt hn) inf_le_right)⟩
    obtain ⟨r,rq,nz,u,hu,miss⟩ := (h a ha).2 q qp pos
    obtain ⟨k,hk⟩ := hu.bddAbove
    exact ⟨r,rq,nz,le_iSup_of_le (k + 1) (le_iInf fun n => le_iInf fun hn =>
      le_iInf fun hna => le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr
      (miss n hna (fun hm => Nat.not_succ_le_self _ (hn.trans (hk hm))))))⟩
  rintro ⟨inf,fin⟩ a ha
  have h (q) (qp : q ≤ p) (pos : q ≠ ⊥) :
      ∃ r ≤ q, r ≠ ⊥ ∧ ∃ k, ∀ n ≥ k, n ∈ a → r ⊓ v n = ⊥ := by
    obtain ⟨k,hk⟩ := compatible_piece pos (qp.trans (fin a ha))
    exact ⟨_,inf_le_left,hk,k,fun n hn he => disjoint_iff.mp
      (le_compl_iff_disjoint_right.mp (inf_le_right.trans (iInf_le_of_le n
        (iInf_le_of_le hn (iInf_le _ he)))))⟩
  constructor
  · intro q qp pos
    obtain ⟨r,rq,rn,k,miss⟩ := h q qp pos
    obtain ⟨n,h'⟩ := compatible_piece rn (((rq.trans qp).trans inf).trans (iInf_le _ k))
    obtain ⟨hn,hv⟩ := positive_inf_join h'
    exact ⟨n,fun he => hv (miss n hn he),
      fun e => hv (bot_unique ((inf_le_inf_right _ rq).trans_eq e))⟩
  intro q qp pos
  obtain ⟨r,rq,rn,k,miss⟩ := h q qp pos
  exact ⟨r,rq,rn,_,finite_lt_nat k,fun n he hn => miss n (le_of_not_gt hn) he⟩

theorem destroyed_iff {K : SetIdeal ℕ} (adm : Admissible K) :
    Destroyed K p ↔ MadMiller.Destroys K p :=
  exists_congr (witness_iff adm)

end InfinitaryCombinatorics.Forcing.IdealEscape
