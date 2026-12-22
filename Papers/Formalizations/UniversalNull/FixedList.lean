import Formalizations.UniversalNull.SectionApprox
import GuardrailColors

/-! Fix the dyadic gap and the clopen list on a set of positive outer
measure. No joint measurability of the section assignments is needed
for this selection. All sets and assignments are internal. -/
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
variable {H Y C Q L : M.Domain}

theoremₛ positive_cell (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (size : M.CardinalLessOrEqual pairs I w)
    (fn : M.IsSetFunctionFromTo pairs f I Q) (big : ¬ Null_d pairs w P T)
    (cover : ∀ b, M.mem b T → ∃ i X, ent i X f ∧ M.mem b X) :
    ∃ i X, ent i X f ∧ ¬ Null_d pairs w P X := by
  obtainₛ L,ran := ⟪ranₛ(f)⟫
  apply Classical.byContradiction
  intro no
  apply big
  apply CantorMass.countable_union Z hw py
    (small_range Z (hw.isOrdinal kp) size fn.1 fn.2.1 ran)
  · intro X hx
    obtain_dep ⟨i,ix⟩ := (ran X).mp hx
    exact Classical.byContradiction fun pos => no ⟨i,X,ix,pos⟩
  intro b hb
  obtain_dep ⟨i,X,ix,bx⟩ := cover b hb
  exact ⟨X,(ran X).mpr ⟨i,ix⟩,bx⟩

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Data_d / data_m (w P Q I R T b F W X) in M using J :=
  ⟪entry_sat_l(b,F,R) ∧ entry_sat_l(b,W,T) ∧ W ⊆ P ∧
    Formula.satisfies_isFunctionFromTo_iff(F,I,Q) ∧
    (∀ i Y, entry_sat_l(i,Y,F) → CantorMass.meas_sat_l(w,P,Y)) ∧
    sectionMeet_sat_l(I,F,W,X)⟫

set_predicate Large_d / large_m (w P Q I R T k b) in M using J :=
  ⟪∃ F W X, Data_d(w,P,Q,I,R,T,b,F,W,X) ∧ ¬ CantorMass.bound_sat_l(w,P,k,X)⟫

set_predicate GoodList_d / goodList_m (w P Q I R T k l j G b) in M using J :=
  ⟪∃ F W X Y, Data_d(w,P,Q,I,R,T,b,F,W,X) ∧ ¬ CantorMass.bound_sat_l(w,P,k,X) ∧
    fits_sat_l(w,P,j,I,F,G) ∧ sectionMeet_sat_l(I,G,W,Y) ∧ ¬ CantorMass.bound_sat_l(w,P,l,Y)⟫
end

theoremₛ positive_gap (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (pow : M.IsPowerSetOf Q P) (sub : M.MemberSubset A P) (pos : ¬ Null_d pairs w P A)
    (good : ∀ b, M.mem b A → ∃ F W X, Data_d pairs w P Q I R T b F W X ∧
      ¬ Null_d pairs w P X) :
    ∃ k, M.mem k w ∧ ∃ B, M.MemberSubset B A ∧ ¬ Null_d pairs w P B ∧
      ∀ b, M.mem b B → Large_d pairs w P Q I R T k b := by
  obtainₛ f,fn,read := ⟪k ∈ w ↦ B ∈ Q | ∀ b, b ∈ B ↔ b ∈ A ∧
    large_sat_l(w,P,Q,I,R,T,k,b)⟫ using pairs
  case total =>
    intro k _
    obtainₛ B,cut := ⟪b ∈ A | large_sat_l(w,P,Q,I,R,T,k,b)⟫ using pairs
    exact ⟨B,cut⟩
  case unique => exact fun _ _ B C u v => Z.1.eq_of_same_members B C fun x => (u x).trans (v x).symm
  case bound => exact fun _ B _ h => (pow B).mpr fun x hx => sub x ((h x).mp hx).1
  obtain_dep ⟨k,B,kb,big⟩ := positive_cell Z hw py (CantorMass.refl Z w) fn pos (by
    intro b hb
    obtain_dep ⟨F,W,X,data,nx⟩ := good b hb
    have xp : M.MemberSubset X P := fun x h => data.2.2.1 x ((data.2.2.2.2.2 x).mp h).1
    have gap : ∃ k, M.mem k w ∧ ¬ Bound_d pairs w P k X :=
      Classical.byContradiction fun no => nx ((null_iff_bound Z hw py xp).mpr
        fun k hk => Classical.byContradiction fun ne => no ⟨k,hk,ne⟩)
    obtain_dep ⟨k,hk,large⟩ := gap
    obtain_dep ⟨B,_,kb⟩ := fn.2.2 k hk
    exact ⟨k,B,kb,(((read k B).mp kb).2 b).mpr ⟨hb,F,W,X,data,large⟩⟩)
  obtain ⟨hk,cut⟩ := (read k B).mp kb
  exact ⟨k,hk,B,fun b h => ((cut b).mp h).1,big,fun b h => ((cut b).mp h).2⟩

section
variable (M : Structure.{u})
set_predicate Allowed_d / allowed_m (O i H) in M :=
  ⟪∀ L, entry_sat_l(i,L,O) → H ∈ L⟫
end

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Candidate_d / candidate_m (w P j O F i H) in M using J :=
  ⟪allowed_sat_l(O,i,H) ∧ approx_sat_l(w,P,j,F,i,H)⟫

set_predicate Available_d / available_m (w P Q I A R T O) in M using J :=
  ⟪∀ b ∈ A, ∀ F W X, data_sat_l(w,P,Q,I,R,T,b,F,W,X) → ∀ j ∈ w, ∀ i ∈ I,
    ∃ H, Candidate_d(w,P,j,O,F,i,H)⟫
end

variable {O : M.Domain}

theoremₛ restricted_choice (pow : M.IsPowerSetOf Q P)
    (choices : ∀ i, M.mem i I → ∃ H, Candidate_d pairs w P j O F i H) :
    ∃ G, M.IsSetFunctionFromTo pairs G I Q ∧
      (∀ i H, ent i H G → Allowed_d M O i H ∧ Clopen_d M w P H) ∧
      Fits_d pairs w P j I F G := by
  let η := (((((Definable.nilEnv w).push w).push P).push j).push O).push F
  let φ : BinarySchema 5 := {
    code := closedₛ candidate_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have read i H : φ.denote η i H ↔ Candidate_d pairs w P j O F i H :=
    readₛ candidate_sat_l pairs Z.1 ((η.push i).push H)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := I) (Y := Q) (by
    intro i hi
    obtain_dep ⟨H,h⟩ := choices i hi
    exact ⟨H,(pow H).mpr h.2.1.1,(read i H).mpr h⟩)
  have spec i H e := (read i H).mp (law i H e)
  refine ⟨G,fg,fun i H e => ⟨(spec i H e).1,(spec i H e).2.1⟩,?_⟩
  intro i hi
  obtain_dep ⟨H,_,ih⟩ := fg.2.2 i hi
  obtain_dep ⟨U,eu,away⟩ := (spec i H ih).2.2
  refine ⟨U,eu,fun x hx => (away x hx).trans ?_⟩
  exact ⟨fun h => ⟨H,ih,h⟩,fun ⟨Y,iy,hy⟩ => (fg.1.2 i Y H iy ih) ▸ hy⟩

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate RestrictedList_d / restrictedList_m () bound in M using J :=
  ⟪∀ w P Q I A R T O, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isPowerSet_iff(Q,P) → finite_sat_l(w,I) →
    A ⊆ P → ¬ CantorMass.null_sat_l(w,P,A) →
    (∀ b ∈ A, ∃ F W X, Data_d(w,P,Q,I,R,T,b,F,W,X) ∧ ¬ CantorMass.null_sat_l(w,P,X)) →
    available_sat_l(w,P,Q,I,A,R,T,O) →
    ∃ k ∈ w, ∃ l ∈ w, ∃ m ∈ w, ∃ j ∈ w, k ∈ l ∧ l ∈ m ∧ m ⊆ j ∧
      thresholds_sat_l(w,P,Q,I,k,l,m,j) ∧
      ∃ G C, Formula.satisfies_isFunctionFromTo_iff(G,I,Q) ∧
        (∀ i H, entry_sat_l(i,H,G) → allowed_sat_l(O,i,H) ∧ CantorMass.clopen_sat_l(w,P,H)) ∧
        C ⊆ A ∧ ¬ CantorMass.null_sat_l(w,P,C) ∧
        ∀ b ∈ C, GoodList_d(w,P,Q,I,R,T,k,l,j,G,b)⟫
end

theoremₛ restricted_list_in_model : RestrictedList_d pairs := by
  intro w P Q I A R T O hw py pow fi sub pos good available
  obtain_dep ⟨k,hk,B,ba,big,gap⟩ := positive_gap Z hw py pow sub pos good
  obtain_dep ⟨l,hl,m,hm,j,hj,kl,lm,mj,est⟩ :=
    section_approx_in_model Z w P Q I hw py pow fi k hk
  refine ⟨k,hk,l,hl,m,hm,j,hj,kl,lm,mj,est,?_⟩
  obtain_dep ⟨D,book'⟩ := CantorMass.book Z w P
  obtainₛ V,space := ⟪I ⟶ D⟫ using pairs
  have sv := Guardrail.root_palette Z hw ⟨ZF.omega_cardinal_l pairs zf hw,CantorMass.refl Z w⟩
    fi (countable_book Z hw py book') space
  obtainₛ L,restrict := ⟪G ∈ V | ∀ i H, entry_sat_l(i,H,G) → allowed_sat_l(O,i,H)⟫
  have size := CantorMass.trans Z (CantorMass.inc Z
    (show M.MemberSubset L V from fun x hx => ((restrict x).mp hx).1)) sv
  obtainₛ f,fn,read := ⟪G ∈ L ↦ C ∈ Q | ∀ b, b ∈ C ↔ b ∈ B ∧
    goodList_sat_l(w,P,Q,I,R,T,k,l,j,G,b)⟫ using pairs
  case total =>
    intro G _
    obtainₛ C,cut := ⟪b ∈ B | goodList_sat_l(w,P,Q,I,R,T,k,l,j,G,b)⟫ using pairs
    exact ⟨C,cut⟩
  case unique => exact fun _ _ V W u v => Z.1.eq_of_same_members V W fun x => (u x).trans (v x).symm
  case bound => exact fun _ C _ h => (pow C).mpr fun x hx => sub x (ba x ((h x).mp hx).1)
  obtain_dep ⟨G,C,gc,pc⟩ := positive_cell Z hw py size fn big (by
    intro b hb
    obtain_dep ⟨F,W,X,data,nx⟩ := gap b hb
    obtain_dep ⟨G,fg,cl,fit⟩ := restricted_choice Z pow
      (available b (ba b hb) F W X data j hj)
    have gl := (space G).mpr ⟨fg.1,fg.2.1,fun i hi => by
      obtain_dep ⟨H,_,ih⟩ := fg.2.2 i hi
      exact ⟨H,(book' H).mpr (cl i H ih).2,ih⟩⟩
    obtain_dep ⟨C,_,gc⟩ := fn.2.2 G ((restrict G).mpr ⟨gl,fun i H ih => (cl i H ih).1⟩)
    obtainₛ Y,meet := ⟪x ∈ W | ∀ i ∈ I, slice_sat_l(G,i,x)⟫
    have ny := (est.2 F G W X Y fit data.2.2.2.2.2 meet).1 nx
    exact ⟨G,C,gc,(((read G C).mp gc).2 b).mpr ⟨hb,F,W,X,Y,data,nx,fit,meet,ny⟩⟩)
  obtain ⟨gl,cut⟩ := (read G C).mp gc
  obtain ⟨gv,allowed⟩ := (restrict G).mp gl
  have fg := (space G).mp gv
  refine ⟨G,C,⟨fg.1,fg.2.1,?_⟩,fun i H e =>
    ⟨allowed i H e,(book' H).mp (fg.output_mem_of_pairMember e)⟩,
    fun b h => ba b ((cut b).mp h).1,pc,fun b h => ((cut b).mp h).2⟩
  intro i hi
  obtain_dep ⟨H,hd,ih⟩ := fg.2.2 i hi
  exact ⟨H,(pow H).mpr ((book' H).mp hd).1,ih⟩

def restrictedList : Sentence := ⟨restrictedList_m,restrictedList_m_freeClosed⟩

theoremₛ derives_restrictedList : Derives ZFC restrictedList := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (restrictedList_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (restricted_list_in_model z)

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate FixedList_d / fixedList_m () bound in M using J :=
  ⟪∀ w P Q I A R T, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isPowerSet_iff(Q,P) → finite_sat_l(w,I) →
    A ⊆ P → ¬ CantorMass.null_sat_l(w,P,A) →
    (∀ b ∈ A, ∃ F W X, Data_d(w,P,Q,I,R,T,b,F,W,X) ∧ ¬ CantorMass.null_sat_l(w,P,X)) →
    ∃ k ∈ w, ∃ l ∈ w, ∃ m ∈ w, ∃ j ∈ w, k ∈ l ∧ l ∈ m ∧ m ⊆ j ∧
      thresholds_sat_l(w,P,Q,I,k,l,m,j) ∧
      ∃ G C, Formula.satisfies_isFunctionFromTo_iff(G,I,Q) ∧
        (∀ i H, entry_sat_l(i,H,G) → CantorMass.clopen_sat_l(w,P,H)) ∧
        C ⊆ A ∧ ¬ CantorMass.null_sat_l(w,P,C) ∧
        ∀ b ∈ C, GoodList_d(w,P,Q,I,R,T,k,l,j,G,b)⟫
end

theoremₛ fixed_list_in_model : FixedList_d pairs := by
  intro w P Q I A R T hw py pow fi sub pos good
  obtainₛ O,empty := ⟪∅[M]⟫
  have avail : Available_d pairs w P Q I A R T O := by
    intro b _ F W X data j hj i hi
    have fn := data.2.2.2.1
    obtain_dep ⟨Y,_,iy⟩ := fn.2.2 i hi
    obtain_dep ⟨U,H,eu,cl,away⟩ := (data.2.2.2.2.1 i Y iy).2 j hj
    refine ⟨H,fun _ ⟨v,_,hv⟩ => (empty v hv).elim,cl,U,eu,?_⟩
    intro x hx
    apply Iff.trans _ (away x hx)
    exact ⟨fun ⟨L,il,hl⟩ => (fn.1.2 i L Y il iy) ▸ hl,fun h => ⟨Y,iy,h⟩⟩
  obtain_dep ⟨k,hk,l,hl,m,hm,j,hj,kl,lm,mj,est,G,C,fn,ok,ca,pc,hit⟩ :=
    restricted_list_in_model Z w P Q I A R T O hw py pow fi sub pos good avail
  exact ⟨k,hk,l,hl,m,hm,j,hj,kl,lm,mj,est,G,C,fn,fun i H e => (ok i H e).2,ca,pc,hit⟩

def fixedList : Sentence := ⟨fixedList_m,fixedList_m_freeClosed⟩

theoremₛ derives_fixedList : Derives ZFC fixedList := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (fixedList_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (fixed_list_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
