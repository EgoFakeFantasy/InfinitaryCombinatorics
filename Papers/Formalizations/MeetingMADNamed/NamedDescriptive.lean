import Formalizations.MeetingMADNamed.NamedConsequences
import Formalizations.MeetingMADNamed.NamedFiniteBorel
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Separation.Hausdorff

/-!
# Descriptive and carrier laws for the remaining named sources

The Solecki carrier is countable and consists of actual clopen subsets
of Cantor space. Global graph and Solecki ideal cap levels are closed.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics

noncomputable section

def HalfCode :=
  {c : Σ n : ℕ, Finset (Fin n → Bool) // 2*c.2.card = 2^c.1}

def halfCodeDecode (c : HalfCode) : HalfClopen :=
  ⟨cylinder c.val.1 c.val.2,⟨c.val.1,c.val.2,c.property,rfl⟩⟩

theorem halfCodeDecode_surjective : Function.Surjective halfCodeDecode := by
  intro C
  obtain ⟨n,T,hT,hC⟩ := C.property
  exact ⟨⟨⟨n,T⟩,hT⟩,Subtype.ext hC.symm⟩

theorem halfClopen_countable : Countable HalfClopen := by
  haveI : Countable HalfCode := inferInstanceAs
    (Countable {c : Σ n : ℕ, Finset (Fin n → Bool) // 2*c.2.card = 2^c.1})
  exact halfCodeDecode_surjective.countable

theorem cylinder_isClopen (n : ℕ) (T : Finset (Fin n → Bool)) :
    IsClopen (cylinder n T) := by
  change IsClopen ((fun x : CantorPoint => fun i : Fin n => x i.val) ⁻¹' (↑T : Set (Fin n → Bool)))
  exact (isClopen_discrete _).preimage (continuous_pi (fun i => continuous_apply i.val))

theorem halfClopen_isClopen (C : HalfClopen) : IsClopen C.val := by
  obtain ⟨n,T,hT,hC⟩ := C.property
  rw [hC]
  exact cylinder_isClopen n T

/-- Every clopen subset of Cantor space has one finite uniform prefix
presentation. The finitary code carrier is therefore the ordinary
clopen carrier with the half-cardinality condition. -/
theorem clopen_exists_finite_prefix (C : Set CantorPoint) (hC : IsClopen C) :
    ∃ n : ℕ, ∃ T : Finset (Fin n → Bool), C = cylinder n T := by
  classical
  have hlocal (x : C) :
      ∃ y : CantorPoint, ∃ n : ℕ, x.val ∈ PiNat.cylinder y n ∧ PiNat.cylinder y n ⊆ C := by
    obtain ⟨V,⟨y,n,rfl⟩,hx,hV⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open x.property hC.isOpen
    exact ⟨y,n,hx,hV⟩
  choose y n hx hsub using hlocal
  have hcover : C ⊆ ⋃ x : C, PiNat.cylinder (y x) (n x) :=
    fun x hxC => Set.mem_iUnion.mpr ⟨⟨x,hxC⟩,hx ⟨x,hxC⟩⟩
  obtain ⟨F,hF⟩ := hC.isClosed.isCompact.elim_finite_subcover
    (fun x : C => PiNat.cylinder (y x) (n x))
    (fun x => PiNat.isOpen_cylinder _ _ _) hcover
  let N := F.sup n
  have hstable (a b : CantorPoint) (he : ∀ i < N, a i = b i) (ha : a ∈ C) :
      b ∈ C := by
    obtain ⟨x,hxF,haX⟩ := Set.mem_iUnion₂.mp (hF ha)
    apply hsub x
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    have hiN : i < N := hi.trans_le (Finset.le_sup (f := n) hxF)
    exact (he i hiN).symm.trans (PiNat.mem_cylinder_iff.mp haX i hi)
  let extend (z : Fin N → Bool) : CantorPoint := fun i =>
    if hi : i < N then z ⟨i,hi⟩ else false
  let T := (Finset.univ : Finset (Fin N → Bool)).filter (fun z => extend z ∈ C)
  refine ⟨N,T,?_⟩
  ext a
  change a ∈ C ↔ (fun i : Fin N => a i.val) ∈ T
  rw [Finset.mem_filter]
  have he : ∀ i < N, a i = extend (fun j : Fin N => a j.val) i := by
    intro i hi
    simp [extend,hi]
  exact ⟨fun ha => ⟨Finset.mem_univ _,hstable _ _ he ha⟩,
    fun ht => hstable _ _ (fun i hi => (he i hi).symm) ht.2⟩

/-- The complement of a monotone cap with finite witnesses is open. -/
theorem finiteWitness_bad_isOpen {X : Type*} (P : Set X → Prop)
    (hm : ∀ A B, A ⊆ B → P A → P B)
    (hf : ∀ A, P A → ∃ W : Finset X, (↑W : Set X) ⊆ A ∧ P ↑W) :
    IsOpen {χ : X → Bool | P (decodeCode χ)} := by
  classical
  let W := {w : Finset X // P ↑w}
  have he : {χ : X → Bool | P (decodeCode χ)} = ⋃ w : W, finiteCylinder w.val := by
    ext χ
    constructor
    · intro h
      obtain ⟨w,hw,hP⟩ := hf _ h
      exact Set.mem_iUnion.mpr ⟨⟨w,hP⟩,mem_finiteCylinder.mpr hw⟩
    · intro h
      obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
      exact hm _ _ (mem_finiteCylinder.mp hw) w.property
  rw [he]
  exact isOpen_iUnion (fun w => finiteCylinder_isOpen w.val)

def globalCliqueBad (r K : ℕ) (S : Set (GlobalEdge r)) : Prop :=
  ∃ V : Finset ℕ, K < V.card ∧ Clique r (graphEdges S) V

theorem globalCliqueBad_finite_witness (r K : ℕ) (S : Set (GlobalEdge r))
    (h : globalCliqueBad r K S) :
    ∃ W : Finset (GlobalEdge r), (↑W : Set (GlobalEdge r)) ⊆ S ∧ globalCliqueBad r K ↑W := by
  classical
  obtain ⟨V,hV,hcl⟩ := h
  let A := {e : GlobalEdge r | e.val ⊆ V}
  have hA : A.Finite := by
    apply (V.powerset.finite_toSet.preimage Subtype.val_injective.injOn).subset
    exact fun e he => Finset.mem_powerset.mpr he
  let W := hA.toFinset
  have hW : (↑W : Set (GlobalEdge r)) = A := hA.coe_toFinset
  refine ⟨W,?_ ,V,hV,?_⟩
  · rw [hW]
    intro e he
    obtain ⟨w,hw,heq⟩ := hcl e.val he e.property
    exact (Subtype.ext heq : w = e) ▸ hw
  · intro e he hr
    refine ⟨⟨e,hr⟩,?_,rfl⟩
    rw [hW]
    exact he

def globalCliqueCapCode (r K : ℕ) : Set (GlobalEdge r → Bool) :=
  {χ | ¬globalCliqueBad r K (decodeCode χ)}

theorem globalCliqueCapCode_closed (r K : ℕ) : IsClosed (globalCliqueCapCode r K) := by
  rw [← isOpen_compl_iff]
  have he : (globalCliqueCapCode r K)ᶜ =
      {χ : GlobalEdge r → Bool | globalCliqueBad r K (decodeCode χ)} := by ext; simp [globalCliqueCapCode]
  rw [he]
  apply finiteWitness_bad_isOpen
  · intro A B hab hA
    obtain ⟨V,hV,hcl⟩ := hA
    exact ⟨V,hV,hcl.mono (Set.image_mono hab)⟩
  · exact globalCliqueBad_finite_witness r K

theorem globalCliqueIdeal_Fsigma (r : ℕ) :
    ∃ C : ℕ → Set (GlobalEdge r → Bool), (∀ K, IsClosed (C K)) ∧
      {χ | (globalCliqueIdeal r).Small (fun e => χ e = true)} = ⋃ K, C K := by
  refine ⟨globalCliqueCapCode r,globalCliqueCapCode_closed r,?_⟩
  ext χ
  change (∃ K, ∀ V, Clique r (graphEdges (decodeCode χ)) V → V.card ≤ K) ↔ _
  constructor
  · rintro ⟨K,hK⟩
    exact Set.mem_iUnion.mpr ⟨K,fun ⟨V,hV,hcl⟩ => not_lt_of_ge (hK V hcl) hV⟩
  · intro h
    obtain ⟨K,hK⟩ := Set.mem_iUnion.mp h
    exact ⟨K,fun V hcl => by by_contra! h; exact hK ⟨V,h,hcl⟩⟩

/-- The projection of a closed relation in a compact product is closed. -/
theorem compact_closed_exists {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (R : Set (X × Y)) (hR : IsClosed R) :
    IsClosed {x : X | ∃ y : Y, (x,y) ∈ R} := by
  have he : {x : X | ∃ y : Y, (x,y) ∈ R} = Prod.fst '' R := by
    ext x
    constructor
    · rintro ⟨y,hy⟩; exact ⟨(x,y),hy,rfl⟩
    · rintro ⟨⟨a,b⟩,h,rfl⟩; exact ⟨b,h⟩
  rw [he]
  exact (hR.isCompact.image continuous_fst).isClosed

theorem graphFC_small_iff_finColor (S : Set (GlobalEdge 2)) :
    graphFCIdeal.Small (· ∈ S) ↔
      ∃ (k : ℕ) (c : ℕ → Fin k), ∀ e ∈ S, Set.InjOn c (↑e.val : Set ℕ) := by
  constructor
  · rintro ⟨c,hc,hcol⟩
    letI : Fintype (Set.range c) := hc.fintype
    let e := Fintype.equivFin (Set.range c)
    let d (x : ℕ) := e ⟨c x,Set.mem_range_self x⟩
    refine ⟨Fintype.card (Set.range c),d,?_⟩
    intro a ha x hx y hy hxy
    exact hcol a ha hx hy (congrArg Subtype.val (e.injective hxy))
  · rintro ⟨k,c,hc⟩
    let d : ℕ → ℕ := fun x => (c x).val
    refine ⟨d,?_ ,?_⟩
    · apply (Finset.range k).finite_toSet.subset
      rintro _ ⟨x,rfl⟩
      exact Finset.mem_range.mpr (c x).isLt
    · intro e he x hx y hy hxy
      exact hc e he hx hy (Fin.ext hxy)

def graphColorRel (k : ℕ) : Set ((GlobalEdge 2 → Bool) × (ℕ → Fin k)) :=
  {p | ∀ e : GlobalEdge 2, ∀ x y : ℕ, x ∈ e.val → y ∈ e.val → x ≠ y →
    p.1 e = false ∨ p.2 x ≠ p.2 y}

theorem graphColorRel_closed (k : ℕ) : IsClosed (graphColorRel k) := by
  have he : graphColorRel k =
      ⋂ e : GlobalEdge 2, ⋂ x : ℕ, ⋂ y : ℕ, ⋂ (_ : x ∈ e.val), ⋂ (_ : y ∈ e.val), ⋂ (_ : x ≠ y),
        {p : (GlobalEdge 2 → Bool) × (ℕ → Fin k) | p.1 e = false ∨ p.2 x ≠ p.2 y} := by
    ext p
    simp [graphColorRel]
  rw [he]
  apply isClosed_iInter; intro e
  apply isClosed_iInter; intro x
  apply isClosed_iInter; intro y
  apply isClosed_iInter; intro hx
  apply isClosed_iInter; intro hy
  apply isClosed_iInter; intro hxy
  have h1 : IsClosed {p : (GlobalEdge 2 → Bool) × (ℕ → Fin k) | p.1 e = false} := by
    change IsClosed ((fun p : (GlobalEdge 2 → Bool) × (ℕ → Fin k) => p.1 e) ⁻¹' ({false} : Set Bool))
    exact (isClosed_discrete _).preimage ((continuous_apply e).comp continuous_fst)
  have h2 : IsClosed {p : (GlobalEdge 2 → Bool) × (ℕ → Fin k) | p.2 x ≠ p.2 y} := by
    change IsClosed ((fun p : (GlobalEdge 2 → Bool) × (ℕ → Fin k) => (p.2 x,p.2 y)) ⁻¹'
      {z : Fin k × Fin k | z.1 ≠ z.2})
    exact (isClosed_discrete _).preimage (by fun_prop)
  exact h1.union h2

def graphFCCapCode (k : ℕ) : Set (GlobalEdge 2 → Bool) :=
  {χ | ∃ c : ℕ → Fin k, ∀ e ∈ decodeCode χ, Set.InjOn c (↑e.val : Set ℕ)}

theorem graphFCCapCode_closed (k : ℕ) : IsClosed (graphFCCapCode k) := by
  have he : graphFCCapCode k = {χ | ∃ c : ℕ → Fin k, (χ,c) ∈ graphColorRel k} := by
    ext χ
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨c,?_⟩
      intro e x y hx hy hxy
      cases h : χ e with
      | false => exact Or.inl h
      | true => exact Or.inr (fun he => hxy (hc e h hx hy he))
    · rintro ⟨c,hc⟩
      refine ⟨c,?_⟩
      intro e he x hx y hy hxy
      by_contra hn
      rcases hc e x y hx hy hn with h | h
      · have h0 : χ e = false := h
        have h1 : χ e = true := he
        exact (by decide : false ≠ true) (h0.symm.trans h1)
      · exact h hxy
  rw [he]
  exact compact_closed_exists _ (graphColorRel_closed k)

theorem graphFCIdeal_Fsigma :
    ∃ C : ℕ → Set (GlobalEdge 2 → Bool), (∀ K, IsClosed (C K)) ∧
      {χ | graphFCIdeal.Small (fun e => χ e = true)} = ⋃ K, C K := by
  refine ⟨graphFCCapCode,graphFCCapCode_closed,?_⟩
  ext χ
  exact (graphFC_small_iff_finColor (decodeCode χ)).trans
    ⟨fun ⟨k,c,hc⟩ => Set.mem_iUnion.mpr ⟨k,c,hc⟩,fun h => by
      obtain ⟨k,c,hc⟩ := Set.mem_iUnion.mp h
      exact ⟨k,c,hc⟩⟩

theorem solecki_small_iff_finite_list (S : Set HalfClopen) :
    soleckiIdeal.Small (· ∈ S) ↔
      ∃ (k : ℕ) (x : Fin k → CantorPoint), ∀ C ∈ S, ∃ i, x i ∈ C.val := by
  classical
  constructor
  · rintro ⟨F,hF,hcov⟩
    letI : Fintype F := hF.fintype
    let e := Fintype.equivFin F
    refine ⟨Fintype.card F,fun i => (e.symm i).val,?_⟩
    intro C hC
    obtain ⟨x,hx,hxC⟩ := hcov C hC
    exact ⟨e ⟨x,hx⟩,by simpa using hxC⟩
  · rintro ⟨k,x,hcov⟩
    exact ⟨Set.range x,Set.finite_range x,fun C hC => by
      obtain ⟨i,hi⟩ := hcov C hC
      exact ⟨x i,Set.mem_range_self i,hi⟩⟩

def soleckiRel (k : ℕ) : Set ((HalfClopen → Bool) × (Fin k → CantorPoint)) :=
  {p | ∀ C : HalfClopen, p.1 C = false ∨ ∃ i, p.2 i ∈ C.val}

theorem soleckiRel_closed (k : ℕ) : IsClosed (soleckiRel k) := by
  have he : soleckiRel k = ⋂ C : HalfClopen,
      {p : (HalfClopen → Bool) × (Fin k → CantorPoint) | p.1 C = false ∨ ∃ i, p.2 i ∈ C.val} := by
    ext p
    simp [soleckiRel]
  rw [he]
  apply isClosed_iInter
  intro C
  have h1 : IsClosed {p : (HalfClopen → Bool) × (Fin k → CantorPoint) | p.1 C = false} := by
    change IsClosed ((fun p : (HalfClopen → Bool) × (Fin k → CantorPoint) => p.1 C) ⁻¹' ({false} : Set Bool))
    exact (isClosed_discrete _).preimage ((continuous_apply C).comp continuous_fst)
  have h2 : IsClosed {p : (HalfClopen → Bool) × (Fin k → CantorPoint) | ∃ i, p.2 i ∈ C.val} := by
    have he : {p : (HalfClopen → Bool) × (Fin k → CantorPoint) | ∃ i, p.2 i ∈ C.val} =
        ⋃ i : Fin k, (fun p : (HalfClopen → Bool) × (Fin k → CantorPoint) => p.2 i) ⁻¹' C.val := by
      ext p
      simp
    rw [he]
    exact isClosed_iUnion_of_finite (fun i => (halfClopen_isClopen C).isClosed.preimage
      ((continuous_apply i).comp continuous_snd))
  exact h1.union h2

def soleckiCapCode (k : ℕ) : Set (HalfClopen → Bool) :=
  {χ | ∃ x : Fin k → CantorPoint, ∀ C ∈ decodeCode χ, ∃ i, x i ∈ C.val}

theorem soleckiCapCode_closed (k : ℕ) : IsClosed (soleckiCapCode k) := by
  have he : soleckiCapCode k = {χ | ∃ x : Fin k → CantorPoint, (χ,x) ∈ soleckiRel k} := by
    ext χ
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x,fun C => ?_⟩
      cases h : χ C with
      | false => exact Or.inl h
      | true => exact Or.inr (hx C h)
    · rintro ⟨x,hx⟩
      refine ⟨x,fun C hC => ?_⟩
      rcases hx C with h | h
      · have h0 : χ C = false := h
        have h1 : χ C = true := hC
        exact False.elim ((by decide : false ≠ true) (h0.symm.trans h1))
      · exact h
  rw [he]
  exact compact_closed_exists _ (soleckiRel_closed k)

theorem soleckiIdeal_Fsigma :
    ∃ C : ℕ → Set (HalfClopen → Bool), (∀ K, IsClosed (C K)) ∧
      {χ | soleckiIdeal.Small (fun e => χ e = true)} = ⋃ K, C K := by
  refine ⟨soleckiCapCode,soleckiCapCode_closed,?_⟩
  ext χ
  exact (solecki_small_iff_finite_list (decodeCode χ)).trans
    ⟨fun ⟨k,c,hc⟩ => Set.mem_iUnion.mpr ⟨k,c,hc⟩,fun h => by
      obtain ⟨k,c,hc⟩ := Set.mem_iUnion.mp h
      exact ⟨k,c,hc⟩⟩

/-- The exact singleton-row isomorphism transports the closed cap
exhaustion to the standard triangular ED_fin carrier. -/
theorem edFinIdeal_Fsigma :
    ∃ C : ℕ → Set (EDFinPoint → Bool), (∀ K, IsClosed (C K)) ∧
      {χ | edFinIdeal.Small (fun p => χ p = true)} = ⋃ K, C K := by
  obtain ⟨C,hC,hEq⟩ := krIdeal_Fsigma 1
  let relabel : (EDFinPoint → Bool) → (KrPoint 1 → Bool) := fun χ p => χ (krToEd p)
  have hcont : Continuous relabel := continuous_pi (fun p => continuous_apply (krToEd p))
  refine ⟨fun K => relabel ⁻¹' C K,fun K => (hC K).preimage hcont,?_⟩
  rw [← Set.preimage_iUnion,← hEq]
  ext χ
  have he : edToKr ⁻¹' decodeCode (relabel χ) = decodeCode χ := by
    ext p
    change χ (krToEd (edToKr p)) = true ↔ χ p = true
    rw [krToEd_edToKr]
  have h := krOne_small_iff_edFin_preimage (decodeCode (relabel χ))
  rw [he] at h
  exact h.symm

theorem krPoint_countable (r : ℕ) : Countable (KrPoint r) :=
  inferInstanceAs (Countable {p : ℕ × Finset ℕ // p.2 ∈ krDomain r p.1})

theorem globalEdge_countable (r : ℕ) : Countable (GlobalEdge r) := inferInstance

theorem edFinPoint_countable : Countable EDFinPoint :=
  inferInstanceAs (Countable {p : ℕ × ℕ // p.2 ∈ edFinDomain p.1})

theorem matrixPoint_countable (r : ℕ) : Countable (MatrixPoint r) :=
  inferInstanceAs (Countable {p : ℕ × List ℕ // p.2 ∈ matrixDomain r p.1})

theorem matrixOmegaPoint_countable : Countable MatrixOmegaPoint :=
  inferInstanceAs (Countable {p : ℕ × List ℕ // p.2 ∈ matrixOmegaDomain p.1})

end

end Formalizations.MeetingMAD

