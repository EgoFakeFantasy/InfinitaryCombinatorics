import TowerProjection

/-! Two distinct partial selection principles. Centered selection uses fewer
than 𝔭 requests. Nested selection uses the strict tower closure hypothesis. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w

/-- Pull an internally finite collection of requests back to finitely
many indices. No bound on the sizes of the original fibres is needed. -/
theoremₛ lift_finite (hw : M.IsOmega w) (sq : seq F α) (ran : M.IsRangeOf pairs S F)
    (sub : M.MemberSubset V S) (size : fin V) :
    ∃ U, M.MemberSubset U α ∧ fin U ∧ ∀ A, M.mem A V → ∃ i, M.mem i U ∧ ent i A F := by
  let φ : BinarySchema 1 := {code := closedₛ entry_m .newest (.bound 1) (.bound 2)}
  let ρ := (Definable.nilEnv w).push F
  have rel A i : φ.denote ρ A i ↔ ent i A F :=
    readₛ entry_sat_l M Z.1 ((ρ.push A).push i) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨g,fg,good⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := V) (Y := α) (by
    intro A ha
    obtain_dep ⟨i,ia⟩ := (ran A).mp (sub A ha)
    exact ⟨i,(sq.2 i).mpr ⟨A,ia⟩,(rel A i).mpr ia⟩)
  obtainₛ U,r := ⟪ranₛ(g)⟫
  refine ⟨U,fun i hi => ((r i).mp hi).elim fun _ h => fg.output_mem_of_pairMember h,
    finite_range Z hw size ⟨fg.1,fg.2.1⟩ r,?_⟩
  intro A ha
  obtain_dep ⟨i,_,ai⟩ := fg.2.2 A ha
  exact ⟨i,(r i).mpr ⟨A,ai⟩,(rel A i).mp (good A i ai)⟩

def Selects (I : kpair_convention_l.Interpretation M) (w s D α : M.Domain)
    (Q : M.Domain → M.Domain → M.Domain → Prop) : Prop :=
  ∃ t v, Sp_inf_d I w t ∧ M.MemberSubset t s ∧ (M.IsSetFunction I v ∧ M.IsDomainOf I t v) ∧
    (∀ n x, Entry_d M n x v → Cell_d M D n x) ∧
    ∀ i, M.mem i α → Along I w t (fun n => ∃ x, Entry_d M n x v ∧ Q i n x)

variable {Q' : M.Domain → M.Domain → M.Domain → Prop}

private theoremₛ extract (hw : M.IsOmega w) (book : Coding pairs w D E) (hs : inf s)
    (ne : ∃ i, M.mem i α) (sq : seq F α)
    (rows : ∀ i A, ent i A F → Flat M w s D E A (Q' i))
    (hb : inf B) (low : ∀ i A, ent i A F → fe B A) : Selects pairs w s D α Q' := by
  obtain_dep ⟨i,hi⟩ := ne
  obtain_dep ⟨A,ia⟩ := (sq.2 i).mp hi
  obtain_dep ⟨t,v,ht,ts,fv,cells,all⟩ := project Z hw book hs hb (rows i A ia) (low i A ia)
  refine ⟨t,v,ht,ts,fv,cells,?_⟩
  intro j hj
  obtain_dep ⟨C,jc⟩ := (sq.2 j).mp hj
  exact project_row Z book (rows j C jc) (all C (low j C jc))

theoremₛ chain_select (hw : M.IsOmega w) (po : ord p) (closed : Closed pairs w p)
    (ao : ord α) (size : card α p) (ne : ∃ i, M.mem i α)
    (spaces : Fibres pairs w D) (hs : inf s)
    (make : ∀ E, ∃ F, seq F α ∧ ∀ i A, ent i A F → Flat M w s D E A (Q' i))
    (ok : ∀ i, M.mem i α → along s (fun n => ∃ x, Cell_d M D n x ∧ Q' i n x))
    (down : ∀ i j, M.mem j α → M.mem i j →
      along s (fun n => ∀ x, Cell_d M D n x → Q' j n x → Q' i n x)) :
    Selects pairs w s D α Q' := by
  obtain_dep ⟨E,book⟩ := coding Z hw spaces
  obtain_dep ⟨F,sq,rows⟩ := make E
  obtain_dep ⟨B,hb,low⟩ := lower Z hw po closed ao size sq (fun i A ia =>
    flat_inf Z hw book hs (rows i A ia) (ok i ((sq.2 i).mpr ⟨A,ia⟩))) (fun i j A C lt ia jc =>
      flat_down Z book (rows i A ia) (rows j C jc) (down i j ((sq.2 j).mpr ⟨C,jc⟩) lt))
  exact extract Z hw book hs ne sq rows hb low

theoremₛ small_select (hw : M.IsOmega w) (pn : PAt_d pairs w p)
    (lt : M.mem α p) (ne : ∃ i, M.mem i α) (spaces : Fibres pairs w D) (hs : inf s)
    (make : ∀ E, ∃ F, seq F α ∧ ∀ i A, ent i A F → Flat M w s D E A (Q' i))
    (ok : ∀ U, M.MemberSubset U α → fin U →
      along s (fun n => ∃ x, Cell_d M D n x ∧ ∀ i, M.mem i U → Q' i n x)) :
    Selects pairs w s D α Q' := by
  obtain_dep ⟨E,book⟩ := coding Z hw spaces
  obtain_dep ⟨F,sq,rows⟩ := make E
  obtain_dep ⟨S,ran⟩ := ZF.exists_range_of_setFunction zf pairs sq.1 sq.2
  have cap := small_range Z (pn.1.1.mem lt) (self_card Z α) sq.1 sq.2 ran
  have centered : Fi_free_centered_d pairs w w S := by
    rintro C ⟨V,sub,fv,meet⟩
    obtain_dep ⟨U,ua,fu,all⟩ := lift_finite Z hw sq ran sub fv
    apply many Z hw book hs
    apply Along.mono Z (Along.both Z hw (on_set Z hw s) (ok U ua fu))
    rintro n ⟨ns,x,cx,q⟩
    refine ⟨x,cx,?_⟩
    intro k hk tag
    apply (meet k).mpr
    refine ⟨hk,?_⟩
    intro A ha
    obtain_dep ⟨i,hi,ia⟩ := all A ha
    exact (rows i A ia k).mpr ⟨hk,n,ns,x,tag,q i hi⟩
  have sets A (ha : M.mem A S) : inf A := by
    obtain_dep ⟨i,ia⟩ := (ran A).mp ha
    obtainₛ U,one := ⟪{i}⟫
    obtainₛ O,emp := ⟪∅[M]⟫
    have fu : fin U := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw emp)
      (fun x => (one x).trans ⟨Or.inr,fun h => h.elim (fun hx => (emp x hx).elim) id⟩)
    have sub : M.MemberSubset U α := fun x hx => ((one x).mp hx).symm ▸ (sq.2 i).mpr ⟨A,ia⟩
    apply flat_inf Z hw book hs (rows i A ia)
    apply Along.mono Z (ok U sub fu)
    rintro n ⟨x,cx,q⟩
    exact ⟨x,cx,q i ((one i).mpr rfl)⟩
  have ex : ∃ B, Sp_pseudo_d pairs w S B :=
    Classical.byContradiction fun no => pn.2.2 α lt S cap ⟨sets,centered,no⟩
  obtain_dep ⟨B,hb,low⟩ := ex
  exact extract Z hw book hs ne sq rows hb (fun i A ia => low A ((ran A).mpr ⟨i,ia⟩))

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
