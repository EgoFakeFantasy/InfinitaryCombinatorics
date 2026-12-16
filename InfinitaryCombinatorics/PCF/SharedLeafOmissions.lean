import InfinitaryCombinatorics.PCF.SignedTailLeaves

/-!
# Exclude all high first-block labels even on non-iterated leaf laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

def firstHatTest (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (t : ℕ × ℕ) (l : Point δ) : Prop :=
  (l,t.1+1) ∈ G (finStep (k i) (t.2+1))

def OmitsFirstBlock (k : Point δ → Cardinal.{u}) (Y : Set (Point δ))
    (i : Point δ) (R : ℕ) : Prop :=
  ∀ U, CutLaw Y i U → ∀ m r, R ≤ r →
    ¬ HasTrueCofinality (frame (horizontalRow k (m+1)) U) (length (finStep (k i) (r+1)))

theorem SignedTailLeaves.bound_row
    (p : SignedTailLeaves T X i (firstHatTest k G i) e x q z Y)
    (h : CutRowData k μ G C) (m : ℕ) :
    ∃ R : ℕ, ∀ U, CutLaw Y i U → ∀ r ≥ R,
      ¬ HasTrueCofinality (frame (horizontalRow k (m+1)) U) (length (finStep (k i) (r+1))) := by
  have aux (U) (hu : CutLaw Y i U) (r) :
      U.Eventually fun l => ((l,m+1) ∈ G (finStep (k i) (r+1)) ↔ z (m,r)) := by
    obtain ⟨j,hj,he⟩ := p.signs (m,r)
    exact U.eventually_mono (U.eventually_and hu.sites (hu.finalSeg _ hj))
      fun l hl => he l hl.1.1 hl.2
  by_cases hz : ∃ r, z (m,r)
  · obtain ⟨t,ht⟩ := hz
    refine ⟨t+1,fun U hu r hr hv => ?_⟩
    have he : U.Eventually fun l => (l,m+1) ∈ G (finStep (k i) (t+1)) :=
      U.eventually_mono (aux U hu t) fun _ hx => hx.mpr ht
    have hle := pairedRow_le_of_generator (h := fun _ => m) h.aleph h.size h.system hu.ultra hv he
    exact (finStep_strictMono (k i) (Nat.succ_lt_succ (show t < r from hr))).not_ge hle
  refine ⟨0,fun U hu r _ hv => ?_⟩
  have he := pairedRow_generator (h := fun _ => m) h.aleph h.size h.system hu.ultra hv
  exact hu.ultra.1.not_eventually_of_forall_not
    (fun _ hx => hz ⟨r,hx.1.mp hx.2⟩) (U.eventually_and (aux U hu r) he)

theorem SignedTailLeaves.omit
    (p : SignedTailLeaves T X i (firstHatTest k G i) e x q z Y)
    (h : CutRowData k μ G C)
    (hi : ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i a τ) :
    ∃ R, OmitsFirstBlock k Y i R := by
  choose d hd using p.bound_row h
  obtain ⟨R,hR⟩ := ((finite_lt_nat a).image d).bddAbove
  refine ⟨R,fun U hu m r hr hv => ?_⟩
  rcases lt_or_ge m a with hm|hm
  · exact hd m U hu r ((hR (mem_image_of_mem d hm)).trans hr) hv
  obtain ⟨_,_,_,hw⟩ := hi U (hu.enlarge p.pool)
  obtain ⟨ν,_,ht,hν⟩ := hw m hm
  exact (finStep_lt_omegaStep (k i) (r+1)).not_ge
    (((lt_finStep_succ _ _).trans_le hν).le.trans_eq (unique_tcf _ ht hv))

end InfinitaryCombinatorics.PCF
