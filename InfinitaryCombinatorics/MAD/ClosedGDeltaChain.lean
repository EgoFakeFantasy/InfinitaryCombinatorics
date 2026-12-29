import InfinitaryCombinatorics.MAD.ChainUltrafilter

/-!
# Closed Gδ sets in the Stone–Čech remainder

Compactness permits a single basic clopen between a closed set and each
open neighborhood. Taking finite intersections of the representing sets
of naturals gives a decreasing chain, including for the empty locus.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set Filter

/-- Use compactness locally without registering a new global instance. -/
theorem compactSpace : CompactSpace FreeUltra := by
  let T := {p : Ultrafilter ℕ | (p : Filter ℕ) ≤ atTop}
  have eq : T = ⋂ V ∈ (atTop : Filter ℕ).sets, {p : Ultrafilter ℕ | V ∈ p} := by
    ext p
    rw [mem_iInter₂]
    exact Filter.le_def (f := (p : Filter ℕ)) (g := atTop)
  have closed : IsClosed T := by
    rw [eq]
    exact isClosed_iInter fun V => isClosed_iInter fun _ => ultrafilter_isClosed_basic V
  exact isCompact_iff_compactSpace.mp closed.isCompact

variable {F U : Set FreeUltra} {s : Set ℕ}

/-- Finite unions of basic clopens are again basic clopens. -/
theorem shadow_between (hf : IsClosed F) (hu : IsOpen U) (sub : F ⊆ U) :
    ∃ a : Set ℕ, F ⊆ shadow a ∧ shadow a ⊆ U := by
  let : CompactSpace FreeUltra := compactSpace
  let B := {a : Set ℕ | shadow a ⊆ U}
  have cover : F ⊆ ⋃ a ∈ B, shadow a := by
    intro p hp
    obtain ⟨a,mem,inc⟩ := local_basis hu (sub hp)
    exact mem_iUnion₂.mpr ⟨a,inc,mem⟩
  obtain ⟨T,inc,fin,cov⟩ := hf.isCompact.elim_finite_subcover_image
    (fun a _ => (clopen a).2) cover
  refine ⟨⋃₀ T,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,mem⟩ := mem_iUnion₂.mp (cov hp)
    exact (Ultrafilter.finite_sUnion_mem_iff (f := p.val) fin).mpr ⟨a,ha,mem⟩
  intro p hp
  obtain ⟨a,ha,mem⟩ := (Ultrafilter.finite_sUnion_mem_iff fin).mp (show ⋃₀ T ∈ p.val from hp)
  exact (show shadow a ⊆ U from inc ha) (show p ∈ shadow a from mem)

/-- Every closed Gδ is the locus of an actually decreasing sequence. -/
theorem closed_gdelta_chain (hf : IsClosed F) (hg : IsGδ F) :
    ∃ A : ℕ → Set ℕ, Antitone A ∧ F = chainLocus A := by
  obtain ⟨V,op,eq⟩ := hg.eq_iInter_nat
  choose B low high using fun n => shadow_between hf (op n) (eq.subset.trans (iInter_subset V n))
  let A (n : ℕ) := ⋂ i ∈ Iic n, B i
  have dec : Antitone A := by
    intro m n le z hz
    exact mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hz i ((show i ≤ m from hi).trans le)
  refine ⟨A,dec,Subset.antisymm ?_ ?_⟩
  · intro p hp n
    change (⋂ i ∈ Iic n, B i) ∈ (p.val : Filter ℕ)
    exact (Filter.biInter_mem (finite_Iic n)).mpr fun i _ => low i hp
  intro p hp
  rw [eq]
  apply mem_iInter.mpr
  intro n
  have sub : A n ⊆ B n := fun _ h => mem_iInter₂.mp h n (mem_Iic.mpr le_rfl)
  exact high n (shadow_subset.mpr (almostSubset_of_subset sub) (hp n))

theorem closed_gdelta_iff_chain :
    IsClosed F ∧ IsGδ F ↔ ∃ A : ℕ → Set ℕ, Antitone A ∧ F = chainLocus A := by
  refine ⟨fun h => closed_gdelta_chain h.1 h.2,?_⟩
  rintro ⟨A,_,rfl⟩
  exact ⟨isClosed_chainLocus A,isGδ_chainLocus A⟩

/-- A basic clopen meeting F can be refined inside F by passing to
an actual infinite subset of its defining set. -/
theorem shadow_inside_closed_gdelta (hf : IsClosed F) (hg : IsGδ F)
    (hit : (shadow s ∩ F).Nonempty) :
    ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ F := by
  obtain ⟨A,_,eq⟩ := closed_gdelta_chain ((clopen s).1.inter hf) ((clopen s).2.isGδ.inter hg)
  rw [eq] at hit
  obtain ⟨b,inf,small⟩ := chainLocus_nonempty_iff.mp hit
  have sub : shadow b ⊆ shadow s ∩ F := (shadow_subset_chainLocus.mpr small).trans eq.symm.subset
  have almost : AlmostSubset b s := shadow_subset.mp (sub.trans inter_subset_left)
  refine ⟨b ∩ s,inter_subset_right,((AlmostSubset.refl b).inter almost).infinite inf,?_⟩
  exact (shadow_subset.mpr (almostSubset_of_subset inter_subset_left)).trans
    (sub.trans inter_subset_right)

/-- The clopen refinement lies in one member of the family, even if
the members overlap. -/
theorem dense_iUnion_shadow {ι : Type*} {D : ι → Set FreeUltra}
    (hd : Dense (⋃ i, D i)) (hc : ∀ i, IsClosed (D i)) (hg : ∀ i, IsGδ (D i))
    (s : Set ℕ) (inf : s.Infinite) :
    ∃ t ⊆ s, t.Infinite ∧ ∃ i, shadow t ⊆ D i := by
  obtain ⟨p,hp,mem⟩ := dense_iff_inter_open.mp hd _ (clopen s).2 (nonempty_iff.mpr inf)
  obtain ⟨i,hi⟩ := mem_iUnion.mp mem
  obtain ⟨t,sub,many,inside⟩ := shadow_inside_closed_gdelta (hc i) (hg i) ⟨p,hp,hi⟩
  exact ⟨t,sub,many,i,inside⟩

/-- Pointwise cover formulation for use with positive selection. -/
theorem dense_shadow (hd : Dense U)
    (cover : ∀ q ∈ U, ∃ F, q ∈ F ∧ F ⊆ U ∧ IsClosed F ∧ IsGδ F)
    (s : Set ℕ) (inf : s.Infinite) :
    ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ U := by
  obtain ⟨p,hp,mem⟩ := dense_iff_inter_open.mp hd _ (clopen s).2 (nonempty_iff.mpr inf)
  obtain ⟨F,hit,sub,hf,hg⟩ := cover p mem
  obtain ⟨t,inc,many,inside⟩ := shadow_inside_closed_gdelta hf hg ⟨p,hp,hit⟩
  exact ⟨t,inc,many,inside.trans sub⟩

end InfinitaryCombinatorics.FreeUltra
