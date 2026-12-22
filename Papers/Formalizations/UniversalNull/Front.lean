import Formalizations.UniversalNull.ForestAction

/-! Refine all labels on a given key at once. The same refinement
works for every branch, even if the branch will only be added later. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {E : M.Domain}
section
variable (M : Structure.{u})
set_predicate DenseLabels_d / denseLabels_m (T R E) in M :=
  ⟪∀ a ∈ T, ∃ c ∈ T, c ∈ E ∧ entry_sat_l(c,a,R)⟫

set_predicate Front_d / front_m (P k E p) in M :=
  ⟪∀ x ∈ P, ∀ a, label_sat_l(p,k,x,a) → a ∈ E⟫

set_predicate Change_d / change_m (n b f k a c) in M :=
  ⟪(k ∈ n ∧ entry_sat_l(a,c,f)) ∨ (k ∉ n ∧ Formula.satisfies_extensionalEq_iff_eq(c,b))⟫

set_predicate Select_d / select_m (E R a c) in M :=
  ⟪c ∈ E ∧ entry_sat_l(c,a,R)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Fronts_d / fronts_m () bound in M using I :=
  ⟪∀ w P X T R b D V, Formula.satisfies_isOmega_iff(w) →
    system_sat_l(w,P,X,T,R,b,D,V) → cond_order_sat_l(T,R,T) → b ∈ T →
    ∀ k ∈ w, ∀ E, denseLabels_sat_l(T,R,E) → ∀ p ∈ D,
    ∃ q ∈ D, entry_sat_l(q,p,V) ∧ front_sat_l(P,k,E,q)⟫

theoremₛ select_labels (h : DenseLabels_d M T R E) :
    ∃ f, M.IsSetFunctionFromTo pairs f T T ∧ ∀ x y, ent x y f → Select_d M E R x y := by
  let ρ := ((Definable.nilEnv E).push E).push R
  let φ : BinarySchema 2 := { code := closedₛ select_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x y : φ.denote ρ x y ↔ Select_d M E R x y := readₛ select_sat_l M Z.1 ..
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := T) (Y := T) (by
    intro x hx
    obtain_dep ⟨y,hy,h⟩ := h x hx
    exact ⟨y,hy,(rel x y).mpr h⟩)
  exact ⟨f,fn,fun x y xy => (rel x y).mp (law x y xy)⟩

theoremₛ fronts_in_model : Fronts_d pairs := by
  intro w P X T R b D V hw sys labels hb k hk E dense p hp
  obtain_dep ⟨f,fn,law⟩ := select_labels Z dense
  obtain_dep ⟨fp,i,hi,li⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨l,s,hl⟩ := hw.1.2 k hk
  obtain_dep ⟨n,hn,ln,in'⟩ := join_nat Z hw hl hi
  have kn := ln k s.predecessor_mem
  have lp := level_mono li in'
  obtainₛ q,fq,read := ⟪u ∈ X ↦ c ∈ T | ∃ j x a, kpair_sat_l(u,j,x) ∧ entry_sat_l(u,a,p) ∧
    change_sat_l(n,b,f,j,a,c)⟫ using pairs
  case total =>
    intro u hu
    obtain_dep ⟨j,_,x,_,key⟩ := (sys.1 u).mp hu
    obtain_dep ⟨a,ha,ua⟩ := fp.2.2 u hu
    by_cases h : M.mem j n
    · obtain_dep ⟨c,_,ac⟩ := fn.2.2 a ha
      exact ⟨c,j,x,a,key,ua,.inl ⟨h,ac⟩⟩
    exact ⟨b,j,x,a,key,ua,.inr ⟨h,rfl⟩⟩
  case unique =>
    rintro u _ c d ⟨j,x,a,key,ua,H⟩ ⟨j',y,a',key',ub,K⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    have eq := fp.1.2 u a a' ua ub
    subst a'
    rcases H with ⟨h,ac⟩ | ⟨h,ac⟩ <;> rcases K with ⟨l,ad⟩ | ⟨l,ad⟩
    · exact fn.1.2 a c d ac ad
    · exact (l h).elim
    · exact (h l).elim
    exact ac.trans ad.symm
  case bound =>
    rintro u c _ ⟨j,x,a,_,_,H⟩
    rcases H with ⟨_,ac⟩ | ⟨_,rfl⟩
    · exact fn.output_mem_of_pairMember ac
    exact hb
  have info j x c (h : Label_d M q j x c) :
      ∃ a, Label_d M p j x a ∧ Change_d M n b f j a c := by
    obtain_dep ⟨u,key,uc⟩ := h
    obtain_dep ⟨_,j',y,a,key',ua,ok⟩ := (read u c).mp uc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    exact ⟨a,⟨u,key,ua⟩,ok⟩
  have put j x a c (h : Label_d M p j x a) (ch : Change_d M n b f j a c) :
      Label_d M q j x c := by
    obtain_dep ⟨u,key,ua⟩ := h
    exact ⟨u,key,(read u c).mpr ⟨fp.input_mem_of_pairMember ua,j,x,a,key,ua,ch⟩⟩
  have hq : M.mem q D := by
    refine (sys.2.1 q).mpr ⟨fq,n,hn,?_,?_⟩
    · intro j hj out x hx
      exact put j x b b (lp.1 j hj out x hx) (.inr ⟨out,rfl⟩)
    intro j hj x hx y hy same c h
    obtain_dep ⟨a,pa,ok⟩ := info j x c h
    exact put j y a c (lp.2 j hj x hx y hy same a pa) ok
  refine ⟨q,hq,(sys.2.2 q p).mpr ⟨hq,hp,?_⟩,?_⟩
  · intro j hj x hx c a hq' ha
    obtain_dep ⟨d,hd,ok⟩ := info j x c hq'
    have eq := unique Z fp ha hd
    subst d
    rcases ok with ⟨_,ac⟩ | ⟨out,rfl⟩
    · exact (law a c ac).2
    have same := unique Z fp (lp.1 j hj out x hx) ha
    exact same ▸ labels.refl c hb
  intro x _ c hc
  obtain_dep ⟨a,_,h⟩ := info k x c hc
  rcases h with ⟨_,ac⟩ | ⟨h,_⟩
  · exact (law a c ac).1
  exact (h kn).elim

def fronts : Sentence := ⟨fronts_m,fronts_m_freeClosed⟩

theoremₛ derives_fronts : Derives ZFC fronts := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (fronts_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (fronts_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
