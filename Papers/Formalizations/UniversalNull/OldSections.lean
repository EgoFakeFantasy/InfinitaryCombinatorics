import Formalizations.UniversalNull.FixedList

/-! Refinement of an outer-positive set by old measurable pieces.
The set on which the clopen list was fixed need not be measurable.
Only the old pieces enter the construction of the supremum. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B S z F G I U E W K u v : M.Domain}

open CantorMass
variable {H Y C Q L O N : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Pieces_d / pieces_m (w P B) in M using J :=
  ⟪(∀ X ∈ B, CantorMass.meas_sat_l(w,P,X)) ∧
    ∀ X ∈ B, ∀ Y ∈ B, ∀ U, (∀ x, x ∈ U ↔ x ∈ X ∧ x ∈ Y) → U ∈ B⟫

/-- Every measurable upper bound of the old pieces below X covers X. -/
set_predicate FromOld_d / fromOld_m (w P B X) in M using J :=
  ⟪∀ Y, CantorMass.meas_sat_l(w,P,Y) →
    (∀ E ∈ B, CantorMass.almost_sat_l(w,P,E,X) → CantorMass.almost_sat_l(w,P,E,Y)) →
    CantorMass.almost_sat_l(w,P,X,Y)⟫
end

theoremₛ old_piece (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (old : Pieces_d pairs w P B) (built : FromOld_d pairs w P B X)
    (ap : M.MemberSubset A P) (pos : ¬ Null_d pairs w P A) (ax : M.MemberSubset A X) :
    ∃ E, M.mem E B ∧ Almost_d pairs w P E X ∧
      ∃ C, M.MemberSubset C A ∧ M.MemberSubset C E ∧ ¬ Null_d pairs w P C := by
  obtainₛ I,cut := ⟪E ∈ B | CantorMass.almost_sat_l(w,P,E,X)⟫ using pairs
  have meas E (h : M.mem E I) := old.1 E ((cut E).mp h).1
  obtain_dep ⟨Y,sup⟩ := supremum Z hw py meas
  have xy := built Y sup.1 (fun E he ex => sup.2.1 E ((cut E).mpr ⟨he,ex⟩))
  obtainₛ U,diff := ⟪x ∈ P | x ∉ A⟫
  apply Classical.byContradiction
  intro no
  have yu : Almost_d pairs w P Y U := by
    apply sup_le Z hw py (fun E h => (meas E h).1) sup
    intro E he
    obtain ⟨eb,ex⟩ := (cut E).mp he
    obtainₛ C,part := ⟪x ∈ E | x ∉ U⟫
    apply (almost_null Z (meas E he).1 part).mpr
    apply Classical.byContradiction
    intro big
    refine no ⟨E,eb,ex,C,?_,fun x h => ((part x).mp h).1,big⟩
    intro x h
    obtain ⟨xe,xu⟩ := (part x).mp h
    exact Classical.byContradiction fun n => xu ((diff x).mpr ⟨(meas E he).1 x xe,n⟩)
  have au := almost_trans Z hw py (almost_incl Z hw P ax) (almost_trans Z hw py xy yu)
  exact pos ((almost_null Z ap (Y := U) (A := A) (fun x =>
    ⟨fun h => ⟨h,fun e => ((diff x).mp e).2 h⟩,And.left⟩)).mp au)

theoremₛ almost_both (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (a : Almost_d pairs w P E X) (b : Almost_d pairs w P E Y)
    (both : ∀ x, M.mem x X → M.mem x Y → M.mem x U) : Almost_d pairs w P E U := by
  intro i hi
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨V,v,f⟩ := a j hj
  obtain_dep ⟨W,u,g⟩ := b j hj
  obtain_dep ⟨L,e,un⟩ := error_add Z hw py hj s.predecessor_mem v u
  refine ⟨L,e,fun x hx no => (un x).mpr ?_⟩
  by_cases xx : M.mem x X
  · exact .inr (g x hx (fun xy => no (both x xx xy)))
  exact .inl (f x hx xx)

section
variable (M : Structure.{u})
set_predicate AllRows_d / allRows_m (P R I X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ ∀ i ∈ I, entry_sat_l(i,x,R)⟫
end
section
variable (J : kpair_convention_l.Interpretation M)
set_predicate RefineRows_d / refineRows_m (w P B R I) in M using J :=
  ⟪(∀ i ∈ I, ∀ Y, (∀ x, x ∈ Y ↔ x ∈ P ∧ entry_sat_l(i,x,R)) → FromOld_d(w,P,B,Y)) →
    ∀ X, allRows_sat_l(P,R,I,X) → ∀ A, A ⊆ X → ¬ CantorMass.null_sat_l(w,P,A) →
      ∀ U ∈ B, A ⊆ U → ∃ E ∈ B, E ⊆ U ∧ CantorMass.almost_sat_l(w,P,E,X) ∧
        ∃ C, C ⊆ A ∧ C ⊆ E ∧ ¬ CantorMass.null_sat_l(w,P,C)⟫
end

theoremₛ refine_rows (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (old : Pieces_d pairs w P B) (fi : Finite_d pairs w I) (R : M.Domain) :
    RefineRows_d pairs w P B R I := by
  let η := ((((Definable.nilEnv w).push w).push P).push B).push R
  let φ : UnarySchema 4 := {
    code := closedₛ refineRows_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read L : φ.denote η L ↔ RefineRows_d pairs w P B R L :=
    readₛ refineRows_sat_l pairs Z.1 (η.push L) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (read I).mp
  refine ZF.finite_ind_l pairs zf hw φ η ?_ ?_ I fi
  · intro L empty
    apply (read L).mpr
    intro _ X rows A _ pos U hu au
    exact ⟨U,hu,fun _ h => h,almost_incl Z hw P (fun x h => (rows x).mpr
      ⟨(old.1 U hu).1 x h,fun i hi => (empty i hi).elim⟩),A,fun _ h => h,au,pos⟩
  intro L i N _ ih ins
  apply (read N).mpr
  intro each X rows A ax pos U hu au
  obtainₛ Y,cut := ⟪x ∈ P | entry_sat_l(i,x,R)⟫
  obtainₛ V,prev := ⟪x ∈ P | ∀ t ∈ L, entry_sat_l(t,x,R)⟫
  have ap x h := ((rows x).mp (ax x h)).1
  obtain_dep ⟨E,he,ey,C,ca,ce,pc⟩ := old_piece Z hw py old
    (each i ((ins i).mpr (.inr rfl)) Y cut) ap pos
    (fun x h => (cut x).mpr ⟨ap x h,((rows x).mp (ax x h)).2 i ((ins i).mpr (.inr rfl))⟩)
  obtainₛ H,meet := ⟪x ∈ E | x ∈ U⟫
  have hh := old.2 E he U hu H meet
  have cv : M.MemberSubset C V := fun x h => (prev x).mpr ⟨ap x (ca x h),fun t ht =>
    ((rows x).mp (ax x (ca x h))).2 t ((ins t).mpr (.inl ht))⟩
  obtain_dep ⟨D,hd,dh,dv,K,kc,kd,pk⟩ := (read L).mp ih
    (fun t ht => each t ((ins t).mpr (.inl ht))) V prev C cv pc H hh
    (fun x h => (meet x).mpr ⟨ce x h,au x (ca x h)⟩)
  have dy := almost_trans Z hw py
    (almost_incl Z hw P (fun x h => ((meet x).mp (dh x h)).1)) ey
  refine ⟨D,hd,fun x h => ((meet x).mp (dh x h)).2,almost_both Z hw py dy dv ?_,
    K,fun x h => ca x (kc x h),kd,pk⟩
  intro x xy xv
  refine (rows x).mpr ⟨((cut x).mp xy).1,?_⟩
  intro t ht
  rcases (ins t).mp ht with h | rfl
  · exact ((prev x).mp xv).2 t h
  exact ((cut x).mp xy).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
