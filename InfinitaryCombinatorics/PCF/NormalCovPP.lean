import InfinitaryCombinatorics.PCF.DiagonalSpectrum
import InfinitaryCombinatorics.PCF.Refinement

/-!
# Finite paths with labels below a diagonal index

The upper-bound argument in Eisworth, *Covering numbers and pcf theory*,
Theorem 2. We close under all successors globally once. For a fixed
list and a proper normal ideal we then close under successors with
labels below the current index only, without intersecting κ many clubs.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X D : Type u} {κ M : Cardinal.{u}} {J : Ideal (Point κ)}

/-- For almost every z, some set of states contains the initial state,
respects the local tests at z and is closed under every label below z.
No bound is imposed on the cardinality of the ambient state space. -/
theorem IsNormalIdeal.traces (hn : IsNormalIdeal J)
    (hk : κ.IsRegular) (hu : ℵ₀ < κ) (r : D → Point κ → D)
    {B : D → Point κ → Prop} (hb : ∀ d, J.Eventually (B d)) (d₀ : D) :
    J.Eventually fun z => ∃ S : Set D, d₀ ∈ S ∧
      ∀ d ∈ S, B d z ∧ ∀ i < z, r d i ∈ S := by
  let test : ℕ → D → Point κ → Prop := Nat.rec B fun _ p d z => ∀ i < z, p (r d i) z
  have good (n : ℕ) (d : D) : J.Eventually (test n d) := by
    induction n generalizing d with
    | zero => exact hb d
    | succ n ih =>
      exact hn.eventually_diag (P := fun i => test n (r d i)) fun _ => ih _
  have hω : #(ULift.{u} ℕ) < κ := by simpa using hu
  apply J.subset_small (hn.complete hk hu hω
    (fun n => {z | ¬ test n.down d₀ z}) (fun _ => good _ d₀))
  intro z hz
  by_contra h
  apply hz
  refine ⟨{d | ∀ n, test n d z},fun n => ?_,?_⟩
  · exact by_contra fun h' => h (mem_iUnion.mpr ⟨⟨n⟩,h'⟩)
  · exact fun d hd => ⟨hd 0,fun i hi n => hd (n+1) i hi⟩

/-- To cover all lists it suffices to make M successors available per
state, with regressive choices of a successor shrinking each least
large cell almost everywhere. The successor list may depend on both
the tested list and the normal ideal, but the catalogue may not. -/
theorem diagonalCover_of_reductions (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ ≤ #X)
    (hm : ℵ₀ ≤ M)
    (step : ∀ P : Cells X κ, ∃ D : Set (Cells X κ), #D ≤ M ∧
      ∀ (g : Point κ → X) (J : Ideal (Point κ)), J.IsProper → IsNormalIdeal J →
        ∃ q : Point κ → D, J.Eventually fun z =>
          ShrinksAt (g z) P ((fun i => (q i).val) '' Iio z)) :
    DiagonalCoverBound X κ M := by
  classical
  choose next hn red using step
  let root : Cells X κ := ⟨{Set.univ},by simpa using (one_lt_aleph0.trans hu).le⟩
  obtain ⟨A,hA,h0,ha⟩ := close_small (isRegular_succ hm) (hm.trans_lt (Order.lt_succ _))
    root next (fun p => Order.lt_succ_iff.mpr (hn p))
  let out (P : Cells X κ) := ⋃₀ {s ∈ P.val | #s ≤ κ}
  refine (diagonalCoverBound_iff hk hu hx).mpr
    ⟨out '' A,mk_image_le.trans (Order.lt_succ_iff.mp hA),?_,?_⟩
  · rintro _ ⟨P,_,rfl⟩
    exact sUnion_size hu.le ((mk_le_mk_of_subset (sep_subset _ _)).trans P.property)
      (fun _ h => h.2)
  intro g J hj hJ
  choose q hq using fun d : A => red d.val g J hj hJ
  let r (d : A) (i : Point κ) : A := ⟨(q d i).val,ha _ d.property (q d i).property⟩
  by_contra! bad
  have hb (d : A) : J.Eventually fun z =>
      ShrinksAt (g z) d.val ((fun i => (r d i).val) '' Iio z) ∧ g z ∉ out d.val := by
    apply J.eventually_and (hq d)
    exact J.subset_small (bad _ (mem_image_of_mem _ d.property)) fun _ h => not_not.mp h
  have traces := hJ.traces hk hu r hb ⟨root,h0⟩
  apply hj
  apply J.subset_small traces
  intro z _
  rintro ⟨S,hroot,hs⟩
  let ranks := {ρ : Cardinal.{u} | ∃ d ∈ S, ∃ C ∈ d.val.val, g z ∈ C ∧ #C = ρ}
  obtain ⟨_,⟨d,hd,C,hC,hxC,rfl⟩,hmin⟩ := Cardinal.lt_wf.has_min ranks
    ⟨_,⟨root,h0⟩,hroot,Set.univ,rfl,mem_univ _,rfl⟩
  obtain ⟨⟨shrink,miss⟩,closed⟩ := hs d hd
  have big : κ < #C := lt_of_not_ge fun h => miss (mem_sUnion.mpr ⟨C,⟨hC,h⟩,hxC⟩)
  obtain ⟨_,⟨i,hi,rfl⟩,B,hB,hxB,lt⟩ := shrink C hC hxC big
    (fun B hb hx' => le_of_not_gt (hmin _ ⟨d,hd,B,hb,hx',rfl⟩))
  exact hmin _ ⟨_,closed i hi,B,hB,hxB,rfl⟩ lt

/-- Select below the row index, even for labels and targets given
only on a subset Z. A fallback section is used only if Z is empty. -/
theorem NormalCofinalOn.select {I : Type u} {a : I → Cardinal.{u}} {F : Set (Section a)}
    (h : NormalCofinalOn a (univ : Set (Point κ → I)) F)
    (hn : IsNormalIdeal J)
    (f₀ : Section a) (Z : Set (Point κ)) (p : Z → I) (v : ∀ z, Point (a (p z))) :
    ∃ q : Point κ → ↥(insert f₀ F), J.Eventually fun z => ∀ hz : z ∈ Z,
      ∃ i < z, v ⟨z,hz⟩ < (q i).val (p ⟨z,hz⟩) := by
  classical
  by_cases hs : Z.Nonempty
  · obtain ⟨x,hx⟩ := hs
    let r (z : Point κ) : Z := if hz : z ∈ Z then ⟨z,hz⟩ else ⟨x,hx⟩
    have hr' {z} (hz : z ∈ Z) : r z = ⟨z,hz⟩ := dif_pos hz
    obtain ⟨q,hq⟩ := h (p ∘ r) (mem_univ _) (fun z => v (r z))
    refine ⟨fun i => ⟨(q i).val,Or.inr (q i).property⟩,J.subset_small (hn.2 _ hq) ?_⟩
    intro z hz
    refine ⟨trivial,?_⟩
    rintro ⟨i,hi,he⟩
    apply hz
    intro hx
    refine ⟨i,hi,?_⟩
    change v (r z) < (q i).val (p (r z)) at he
    rwa [hr' hx] at he
  · exact ⟨fun _ => ⟨f₀,mem_insert _ _⟩,
      J.eventually_of_forall fun z hz => (hs ⟨z,hz⟩).elim⟩

/-- Eisworth, Theorem 2 (1) ≤ (2). The cell cofinalities may occur
many times; use the common family for all enumerations of the large
cells and carry the medium-size pieces along every transition. -/
theorem diagonalCover_of_spectrum (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hx : κ < #X) (hb : ∀ τ ∈ NormalSpectrum κ #X, τ ≤ M) :
    DiagonalCoverBound X κ M := by
  classical
  have hm := (hu.trans hx).le.trans ((normalSpectrum_base hk hu hx).trans (csSup_le' hb))
  apply diagonalCover_of_reductions hk hu hx.le hm
  intro P
  let cf (C : Set X) := (#C).ord.cof
  let large := {C ∈ P.val | κ < cf C}
  have hlarge : #large ≤ κ := (mk_le_mk_of_subset (sep_subset _ _)).trans P.property
  let a (C : large) := cf C.val
  have hp (C : large) : κ < a C := C.property.2
  have big (C : large) : κ < #C.val := (hp C).trans_le (Ordinal.cof_ord_le _)
  have hr (C : large) : (a C).IsRegular :=
    isRegular_cof (Cardinal.isSuccLimit_ord (hu.trans (big C)).le)
  have hsup : ∀ τ ∈ NormalSpectrumOn a (univ : Set (Point κ → large)), τ ≤ M := by
    rintro τ ⟨p,_,h⟩
    exact hb τ (mem_normalSpectrum_iff.mpr ⟨a ∘ p,fun i => hr _,fun i => hp _,
      fun i => (Ordinal.cof_ord_le _).trans (mk_set_le (p i).val),h⟩)
  obtain ⟨F,hF,h⟩ := (normalCofinalOn_iff hk hu hr hp
    (fun i => hlarge.trans_lt (hp i))).mpr hsup
  let f₀ : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  let D := insert f₀ F
  have hD : #D ≤ M :=
    mk_insert_le.trans ((add_le_add hF le_rfl).trans_eq (add_one_eq hm))
  choose L hL hl using fun C : large =>
    cell_filtration C.val (hu.trans (big C)).le (a C) rfl
  let med := {C ∈ P.val | κ < #C ∧ cf C ≤ κ}
  choose R hR hr' using fun C : med =>
    cell_filtration C.val (hu.trans C.property.2.1).le (cf C.val) rfl
  let pieces := ⋃ C : med, range (R C)
  have hpieces : #pieces ≤ κ := union_size hu.le
    ((mk_le_mk_of_subset (sep_subset _ _)).trans P.property)
    (fun C => mk_range_le.trans ((mk_ord_toType _).trans_le C.property.2.2))
  let next (d : D) : Cells X κ :=
    ⟨pieces ∪ range (fun C : large => L C (d.val C)),
      (mk_union_le _ _).trans ((add_le_add hpieces (mk_range_le.trans hlarge)).trans_eq
        (add_eq_self hu.le))⟩
  refine ⟨range next,mk_range_le.trans hD,?_⟩
  intro g J _ hJ
  let Z := {z | ∃ C : large, g z ∈ C.val ∧ ∀ B ∈ P.val, g z ∈ B → #C.val ≤ #B}
  choose c hc using fun z : Z => z.property
  choose v hv using fun z : Z => hl (c z) (g z.val) (hc z).1
  obtain ⟨q,hq⟩ := h.select hJ f₀ Z c v
  obtain ⟨i₀⟩ : Nonempty (Point κ) :=
    (aleph0_le_mk_iff.mp (hu.le.trans_eq (mk_ord_toType _).symm)).nonempty
  have ht : J.Eventually fun z => i₀ < z :=
    J.subset_small (hJ.2 _ (point_ns_bounded hk i₀)) fun _ h' => le_of_not_gt h'
  refine ⟨fun i => ⟨_,mem_range_self (q i)⟩,J.eventually_mono (J.eventually_and hq ht) ?_⟩
  intro z hz C hC hxC hbig hleast
  by_cases hcf : κ < cf C
  · let y : Z := ⟨z,⟨C,hC,hcf⟩,hxC,hleast⟩
    obtain ⟨i,hi,hle⟩ := hz.1 y.property
    exact ⟨_,mem_image_of_mem _ hi,_,Or.inr (mem_range_self (c y)),hv y _ hle.le,
      (hL (c y) _).trans_le ((hc y).2 C hC hxC)⟩
  · let t : med := ⟨C,hC,hbig,le_of_not_gt hcf⟩
    obtain ⟨y,hy⟩ := hr' t _ hxC
    exact ⟨_,mem_image_of_mem _ hz.2,R t y,Or.inl (mem_iUnion.mpr ⟨t,mem_range_self y⟩),
      hy y le_rfl,hR t y⟩

/-- Theorem 2 (1) = (2). -/
theorem diagonalCov_eq_spectrum (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ < #X) :
    diagonalCov X κ = sSup (NormalSpectrum κ #X) := by
  have spec := diagonalCov_spec X hk hu hx.le
  have hc : DiagonalCoverBound X κ (diagonalCov X κ) := spec.1
  refine le_antisymm (spec.2 (diagonalCover_of_spectrum hk hu hx
    (fun _ h => le_csSup (normalSpectrum_bdd _ _) h))) (csSup_le' ?_)
  intro τ h
  obtain ⟨a,hr,hp,hl,ht⟩ := mem_normalSpectrum_iff.mp h
  obtain ⟨D,hD,hd⟩ := hc.cofinal hr hp hl
  exact ((hd id (mem_univ _)).lower hk hu ht).trans hD

/-- Theorem 2 (1) = (3), the normal covering versus pseudopower formula. -/
theorem diagonal_cov_pp (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ < #X) :
    diagonalCov X κ = #X + sSup (NormalValues κ #X) :=
  (diagonalCov_eq_spectrum hk hu hx).trans (normalSpectrum_eq hk hu hx)

/-- Theorem 2 (1) = (4). This presentation of the full interval
need not be injective or progressive. -/
theorem diagonalCov_eq_cofinality {I : Type u} {a : I → Cardinal.{u}}
    (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hx : κ < #X) (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ρ, ρ.IsRegular → κ < ρ → ρ ≤ #X → ρ ∈ range a) :
    diagonalCov X κ = normalCofinalityOn a (univ : Set (Point κ → I)) := by
  have hc : DiagonalCoverBound X κ (diagonalCov X κ) := (diagonalCov_spec X hk hu hx.le).1
  refine le_antisymm ?_ (hc.product_le hk hu hr ha hb)
  rw [diagonalCov_eq_spectrum hk hu hx]
  exact csSup_le' fun _ h => normalSpectrum_product_le h hk hu hr ha hall

end InfinitaryCombinatorics.PCF
