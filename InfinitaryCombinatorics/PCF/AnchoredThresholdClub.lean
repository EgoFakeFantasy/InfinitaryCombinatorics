import InfinitaryCombinatorics.PCF.FullRowTransfer

/-!
# A common refinement of all stationary trace levels

Each level has stationary anchors. We intersect only clubs.
The anchor j is not required to come from any fixed level.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

/-- The inner law is allowed to vary with the pair, as is its threshold. -/
def TerraceReflection (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (C D : Set (Point δ)) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, j < i →
    ∃ T ⊆ C, ∃ d, TracePlateau k μ B T d ∧ ∃ V, CutLaw T i V ∧ RowAnchor μ B j V

theorem TraceTerrace.reflected_club (h : TraceTerrace k μ B C P r)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hB : JechSystem (rowArray k) B) (hC : IsClub C) :
    ∃ D ⊆ C, IsClub D ∧ TerraceReflection k μ B C D := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose F hF hf using fun d => row_anchor_club hd hu hk hB
    (h.level d).stationary (h.level d).rows
  refine ⟨C ∩ ⋂ d, F d,inter_subset_left,hC.inter hcf (IsClub.iInter hcf hω hF),?_⟩
  intro i hi j hj hji
  obtain ⟨d,hd'⟩ := h.cover _ hj.1
  exact ⟨P d,h.below d,r d,h.level d,
    hf d i (mem_iInter.mp hi.2 d) j ⟨hd',mem_iInter.mp hj.2 d⟩ hji⟩

theorem FiniteRowClub.terrace_reflection (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hA : IsClub A) :
    ∃ D ⊆ A, IsClub D ∧ ∃ B, JechSystem (rowArray k) B ∧ TerraceReflection k μ B A D := by
  obtain ⟨Y,hY,_,F,_,_,_,h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  obtain ⟨Z,hZ,hz,hr⟩ := h.levels.reflected_club hd hu hk h.system h.ambient
  refine ⟨Z,hZ.trans hY,hz,F,h.system,?_⟩
  intro i hi j hj hji
  obtain ⟨S',hs,ht⟩ := hr i hi j hj hji
  exact ⟨S',hs.trans hY,ht⟩

end InfinitaryCombinatorics.PCF
