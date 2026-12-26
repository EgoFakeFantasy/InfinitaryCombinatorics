import Formalizations.CHBracket.OmegaFusion
import Formalizations.CHBracket.ConcreteFront
import InfinitaryCombinatorics.Forcing.SacksReading

/-!
# The Sacks property for the mixed iteration

A stage decides an initial segment under each of its finitely many
faces. The block schedule allows an arbitrary positive width tending
to infinity, with no monotonicity assumption. Alphabets may vary and
need not be countable.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

open Invariants Invariants.Localization

def width (k : ℕ) : ℕ := (2^k)^((k+1)*(k+1))

theorem blocks {h : ℕ → ℕ} (pos : ∀ n, 0 < h n) (grow : Tendsto h atTop atTop) :
    ∃ bound : ℕ → ℕ, ∀ n, ∃ k, n < bound k ∧ width k ≤ h n := by
  choose cut hcut using fun k => eventually_atTop.mp (grow.eventually (eventually_ge_atTop (width k)))
  let bound (k : ℕ) := max (k+1) (cut (k+1))
  refine ⟨bound,fun n => ?_⟩
  have ex : ∃ k, n < bound k := ⟨n,(Nat.lt_succ_self _).trans_le (le_max_left _ _)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => simp only [width,pow_zero,one_pow]; exact pos n
  | succ k =>
    have l : k < Nat.find ex := e.symm ▸ Nat.lt_succ_self k
    exact hcut _ n ((le_max_right _ _).trans (le_of_not_gt (Nat.find_min ex l)))

theorem face_bound (S : Finset Λ) (k : ℕ) (l : S.card ≤ (k+1)*(k+1)) :
    Fintype.card (Assignment S k) ≤ width k := by
  simp only [Assignment,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe,width]
  exact Nat.pow_le_pow_right (by positivity) l

variable [OrderBot Λ] [WellFoundedLT Λ]

omit [OrderBot Λ] [WellFoundedLT Λ] in
theorem face_cover (p : Full D) (S : Finset Λ) (k : ℕ) :
    cone p ≤ ⨆ σ : Assignment S k, cone (Plan.face S σ p) := by
  apply cone_le_iSup_iff.mpr
  intro q le
  obtain ⟨r,l,w,h⟩ := Plan.predense le S k
  exact ⟨r,l,stamp _ w,by rw [Plan.face_stamp]; exact cone_mono h⟩

theorem read_prefix {Y : ℕ → Type} {v : ∀ n, Y n → Completion (Full D)}
    (hv : PartitionName v) (p : Full D) (bound : ℕ → ℕ) :
    ∃ q ≤ p, ∃ S : ℕ → Finset Λ, Monotone S ∧ ∀ k,
      (S k).card ≤ (k+1)*(k+1) ∧
      ∀ σ : Assignment (S k) k, ∀ n < bound k, ∃ j, cone (Plan.face (S k) σ q) ≤ v n j := by
  let R (g : Guard Λ) (q : Full D) := ∀ σ : Assignment g.1 g.2,
    ∀ n < bound g.2, ∃ j, cone (Plan.face g.1 σ q) ≤ v n j
  have down (g : Guard Λ) (q r : Full D) (h : Plan.Pure g q r) (u : R g q) : R g r := by
    intro σ n hn
    obtain ⟨j,l⟩ := u σ n hn
    exact ⟨_,(cone_mono (h.keep (full σ))).trans l⟩
  have dense (g : Guard Λ) (q : Full D) : ∃ r, Plan.Pure g q r ∧ R g r := by
    refine (fronts D).decide g q (fun t => ∀ n < bound g.2, ∃ j, cone t ≤ v n j) ?_ ?_
    · intro t u le h n hn
      obtain ⟨j,l⟩ := h n hn
      exact ⟨j,(cone_mono le).trans l⟩
    exact fun t _ => hv.decide_initial _ t
  obtain ⟨q,l,S,m,h⟩ := Plan.omega_fusion p ∅ R down dense
  exact ⟨q,l,S,m,fun k => ⟨by simpa using (h k).2.1,(h k).2.2⟩⟩

theorem reading {Y : ℕ → Type} {v : ∀ n, Y n → Completion (Full D)}
    (hv : PartitionName v) {h : ℕ → ℕ}
    (pos : ∀ n, 0 < h n) (grow : Tendsto h atTop atTop) (p : Full D) :
    ∃ q ≤ p, ∃ s : Slalom Y h, ∀ n, cone q ≤ event (v n) (· ∈ s.val n) := by
  obtain ⟨b,hb⟩ := blocks pos grow
  obtain ⟨q,l,S,_,read⟩ := read_prefix hv p b
  have each (n) : ∃ F : Finset (Y n), F.card ≤ h n ∧ cone q ≤ event (v n) (· ∈ F) := by
    obtain ⟨k,kn,le⟩ := hb n
    choose y hy using fun σ => (read k).2 σ n kn
    refine ⟨Finset.univ.image y,Finset.card_image_le.trans ?_,
      (face_cover q (S k) k).trans (iSup_le fun σ => ?_)⟩
    · rw [Finset.card_univ]
      exact (face_bound _ _ (read k).1).trans le
    exact (hy σ).trans (le_iSup_of_le (y σ)
      (le_iSup_of_le (Finset.mem_image_of_mem _ (Finset.mem_univ σ)) le_rfl))
  choose s hs hq using each
  exact ⟨q,l,⟨s,hs⟩,hq⟩

theorem sacks (D : Λ → Type) [∀ i, Inhabited (D i)] : SacksProperty (Completion (Full D)) := by
  intro h pos grow v hv a nz
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ nz
  obtain ⟨q,le,s,cap⟩ := reading hv pos grow p
  exact ⟨_,(cone_mono le).trans l,cone_pos q,s,cap⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
