import InfinitaryCombinatorics.InnerModel.Guessing.NativeRows

/-! # The full-graph interpretation of Pr(μ,κ)

Both directions quantify over every internal test. For a test of
infinite initial order type, containment below an ordinal and strict
accumulation there are equivalent to that ordinal being its supremum.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal
open ShelahGuessing
variable {μ κ θ χ : Cardinal.{u}} {α : Ordinal.{u}}
variable {E : Set (Point μ)} {P : Point μ → Set (Set (Point μ))} {F : V.{u}.Domain}

theorem presented_subset {x : V.{u}.Domain}
    (h : V.MemberSubset x (ordinals.val α)) : ∃ A : Set α.ToType, x = subset A :=
  ⟨_,(subset_row h).symm⟩

theorem point_accumulation [NoMaxOrder α.ToType] (x : α.ToType) (A : Set α.ToType) :
    Oc_acc_d (M := V) (subset A) (ordinals.point x) ↔ x ∈ StrictLimitPoints A := by
  obtain ⟨y,xy⟩ := exists_gt x
  exact acc_point_iff xy A

theorem read_guesses [NoMaxOrder (Point μ)] (inf : ℵ₀ ≤ κ)
    (h : Witness (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val μ.ord)
      (ordinals.val κ.ord) (subset E) F) (read : ReadsRows E P F) : Guesses μ κ E P := by
  obtain ⟨club,mul,rows,early,interval⟩ := h
  have hc := (ordinals.full_club_iff (inOrdinal E)).mp club
  rw [row_subset] at hc
  refine ⟨hc,?_,?_,?_,?_,?_,?_⟩
  · exact fun j hj => (multiple_iff j).mp (mul _ ((point_subset_iff _ _).mpr hj))
  · intro j hj T ht
    have table := (rows.2.1 _ _ (read j hj)).2
    exact (table_iff j T).mp (table _ ((mem_family _ _).mpr ⟨T,ht,rfl⟩))
  · intro i hi j hj ij
    exact family_subset_iff.mp (rows.2.2 _ _ _ _ (read i hi) (read j hj)
      (ordinals.point_lt.mpr ij))
  · exact fun j hj => (below_size_iff (familyPresentation (P j)) μ).mp
      (rows.2.1 _ _ (read j hj)).1
  · intro A ty γ lub acc
    obtain ⟨sub,ac,_⟩ := test_limit ty (isRegular_cof (isSuccLimit_ord inf)).aleph0_le lub
    obtain ⟨b,bg,ea,trace,Q,edge,t,tq,hit⟩ := early _ (inOrdinal A) ((ofType_iff _ _).mpr ty)
      _ (ordinals.point_mem γ) ((subset_below_iff _ _).mpr sub)
      ((point_accumulation _ _).mpr ac) ((point_accumulation _ _).mpr acc)
    obtain ⟨j,jg,rfl⟩ := ordinals.below bg
    rw [row_eq rows read edge] at tq
    obtain ⟨T,ht,rfl⟩ := (mem_family _ _).mp tq
    exact ⟨j,(point_accumulation j E).mp ea,jg,T,ht,
      (trace_size_iff A j κ).mp trace,(hit_iff T A).mp hit⟩
  intro i hi j hj A sub ty
  have aj : A ⊆ Iio j := fun x h => (sub h).2
  have low : ∀ x, V.mem x (subset A) → ¬ V.mem x (ordinals.point i) := by
    intro x h m
    obtain ⟨y,hy,rfl⟩ := (mem_subset _ _).mp h
    exact (ordinals.point_lt.mp m).not_ge (sub hy).1
  obtain ⟨Q,edge,t,tq,tj,high,hit⟩ := interval _ _ ((next_iff E i j).mpr ⟨hi,hj⟩)
    _ ((subset_below_iff A j).mpr aj) low ((ofType_iff _ _).mpr ty)
  rw [row_eq rows read edge] at tq
  obtain ⟨T,ht,rfl⟩ := (mem_family _ _).mp tq
  refine ⟨T,ht,?_,(hit_iff T A).mp hit⟩
  exact fun x h => ⟨ordinals.point_lt.mp (high _ ((point_subset_iff x T).mpr h)),
    (subset_below_iff T j).mp tj h⟩

theorem write_early [NoMaxOrder (Point μ)] (h : Guesses μ κ E P) (read : ReadsRows E P F) :
    Early (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val μ.ord)
      (ordinals.val κ.ord) (subset E) F := by
  intro X xm ot g gm xg ac ea
  obtain ⟨A,rfl⟩ := presented_subset xm
  obtain ⟨γ,rfl⟩ := ordinals.points gm
  have co : ShelahGuessing.CofinalIn A γ :=
    ⟨(subset_below_iff _ _).mp xg,(point_accumulation _ _).mp ac⟩
  obtain ⟨j,hj,jg,T,ht,small,hit⟩ :=
    h.accumulation A ((ofType_iff A κ).mp ot) γ co.lub ((point_accumulation _ _).mp ea)
  have je := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed hj
  exact ⟨_,ordinals.point_lt.mpr jg,(point_accumulation _ _).mpr hj,
    (trace_size_iff A j κ).mpr small,_,read j je,_,
    (mem_family _ _).mpr ⟨T,ht,rfl⟩,(hit_iff T A).mpr hit⟩

theorem write_intervals (h : Guesses μ κ E P) (read : ReadsRows E P F) :
    Intervals (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val κ.ord) (subset E) F := by
  intro a b step X xb low ot
  obtain ⟨j,hj,rfl⟩ := (mem_subset E _).mp step.2.1
  obtain ⟨i,_,rfl⟩ := ordinals.below step.2.2.1
  obtain ⟨hi,least⟩ := (next_iff E i j).mp step
  have xm : V.MemberSubset X (ordinals.val μ.ord) := fun x m =>
    ordinals.transitive _ _ (ordinals.point_mem j) x (xb x m)
  obtain ⟨A,rfl⟩ := presented_subset xm
  have sub : A ⊆ Ico i j := by
    intro x m
    have h' := (point_subset_iff x A).mpr m
    exact ⟨le_of_not_gt fun l => low _ h' (ordinals.point_lt.mpr l),ordinals.point_lt.mp (xb _ h')⟩
  obtain ⟨T,ht,cut,hit⟩ := h.interval i hi j least A sub ((ofType_iff A κ).mp ot)
  refine ⟨_,read j hj,_,(mem_family _ _).mpr ⟨T,ht,rfl⟩,
    (subset_below_iff T j).mpr (fun _ m => (cut m).2),?_,(hit_iff T A).mpr hit⟩
  intro z m
  obtain ⟨x,hx,rfl⟩ := (mem_subset T _).mp m
  exact ordinals.point_lt.mpr (cut hx).1

/-- Exact agreement of the two five-clause principles. -/
theorem localPr_iff :
    LocalPr (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val μ.ord)
      (ordinals.val κ.ord) ↔ Pr μ κ := by
  constructor
  · rintro ⟨ik,_,km,B,F,h⟩
    have inf := omega_infinite_iff.mp ik
    have lt := ord_lt_ord.mp (ordinals.lt.mp km)
    let : NoMaxOrder (Point μ) := Cardinal.noMaxOrder (inf.trans lt.le)
    obtain ⟨E,rfl⟩ := presented_subset h.1.1.1
    obtain ⟨P,read⟩ := read_rows h.2.2.1
    exact ⟨inf,lt,E,P,read_guesses inf h read⟩
  rintro ⟨inf,lt,E,P,h⟩
  let : NoMaxOrder (Point μ) := Cardinal.noMaxOrder (inf.trans lt.le)
  obtain ⟨F,rows,read⟩ := write_rows h
  refine ⟨omega_infinite_iff.mpr inf,ordinals.cardinal μ,ordinals.into (ord_lt_ord.mpr lt),
    subset E,F,?_,?_,rows,write_early h read,write_intervals h read⟩
  · apply (ordinals.full_club_iff (inOrdinal E)).mpr
    rw [row_subset]
    exact h.club
  intro z m
  obtain ⟨j,hj,rfl⟩ := (mem_subset E _).mp m
  exact (multiple_iff _).mpr (h.multiple j hj)

end InfinitaryCombinatorics.DoddJensen.Guessing
