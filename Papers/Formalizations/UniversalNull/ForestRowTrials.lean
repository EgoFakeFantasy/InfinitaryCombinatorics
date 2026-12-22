import Formalizations.UniversalNull.ForestDirected
import Formalizations.UniversalNull.ProductTrials

/-! Take finite products of directed votes without requiring a measure
on the product in advance. The induction maintains all full rows and
tests only the coordinates already installed. -/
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

variable {I U J F G H K A S z B E Y W L Q : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {N O C Z' E' J' I' L' Q' Y' v u : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate LabelTrials_d / labelTrials_m (w T R J H L G) in M using K₀ :=
  ⟪trials_sat_l(w,J,H,L) ∧
    (∀ j ∈ J, ∃ Y, Birth.base_sat_l(T,R,T,Y) ∧ ∀ a ∈ T, vote_sat_l(G,a,j) ↔ a ∈ Y) ∧
    ∀ a ∈ T, ∃ n ∈ w, frequent_sat_l(L,G,n,a)⟫

set_predicate RowTrials_d / rowTrials_m (w T R X K) in M using K₀ :=
  ⟪∃ N Q O F, trials_sat_l(w,N,Q,O) ∧
    (∀ j ∈ N, ∃ U, choices_sat_l(K,T,R,U) ∧
      ∀ f ∈ X, vote_sat_l(F,f,j) ↔ accepted_sat_l(K,U,f)) ∧
    ∀ f ∈ X, ∃ n ∈ w, frequent_sat_l(O,F,n,f)⟫

set_predicate PartialTrials_d / partialTrials_m (w T R X I K) in M using K₀ :=
  ⟪K ⊆ I → RowTrials_d(w,T,R,X,K)⟫
end

theoremₛ empty_trials (X : M.Domain) (hb : M.mem b T) (lab : LabelTrials_d pairs w T R J H L G)
    (empty : ∀ i, ¬ M.mem i K) : RowTrials_d pairs w T R X K := by
  obtainₛ B,pow := ⟪𝒫(X)⟫
  obtainₛ F,fn,read := ⟪j ∈ J ↦ Y ∈ B | Y = X⟫ using pairs
  case bound => exact fun _ _ _ eq => (pow _).mpr (by rw [eq]; exact fun _ h => h)
  have all j (hj : M.mem j J) f (hf : M.mem f X) : Vote_d M F f j := ⟨X,(read j X).mpr ⟨hj,rfl⟩,hf⟩
  refine ⟨J,H,L,F,lab.1,?_,?_⟩
  · intro j hj
    exact ⟨K,fun i hi => (empty i hi).elim,fun f hf =>
      ⟨fun _ i hi => (empty i hi).elim,fun _ => all j hj f hf⟩⟩
  intro f hf
  obtain_dep ⟨n,hn,fr⟩ := lab.2.2 b hb
  exact ⟨n,hn,frequency_mono Z lab.1 (fun j hj _ => all j hj f hf) fr⟩

include Z in
theoremₛ insert_choice (old : Choices_d M K T R U) (base : Birth.Base_d M T R T Y)
    (fresh : ¬ M.mem i K) (ins : ∀ j, M.mem j E ↔ M.mem j K ∨ j = i) :
    ∃ W, Choices_d M E T R W ∧ ∀ f, Accepted_d M E W f ↔
      Accepted_d M K U f ∧ ∀ a, ent i a f → M.mem a Y := by
  obtainₛ P,pow := ⟪𝒫(T)⟫
  obtainₛ W,fn,read := ⟪j ∈ E ↦ V ∈ P |
    (j ∈ K ∧ entry_sat_l(j,V,U)) ∨ (j = i ∧ V = Y)⟫ using pairs
  case total =>
    intro j hj
    rcases (ins j).mp hj with h | rfl
    · obtain_dep ⟨V,jv,_⟩ := old j h
      exact ⟨V,.inl ⟨h,jv⟩⟩
    exact ⟨Y,.inr ⟨rfl,rfl⟩⟩
  case unique =>
    intro j _ A B first second
    rcases first with ⟨h,ja⟩ | ⟨ji,ay⟩ <;> rcases second with ⟨g,jb⟩ | ⟨ji',by'⟩
    · obtain_dep ⟨V,_,_,uniq⟩ := old j h
      exact (uniq A ja).symm.trans (uniq B jb)
    · exact (fresh (ji' ▸ h)).elim
    · exact (fresh (ji ▸ g)).elim
    exact ay.trans by'.symm
  case bound =>
    intro j V _ v
    apply (pow V).mpr
    rcases v with ⟨h,jv⟩ | ⟨_,rfl⟩
    · obtain_dep ⟨D,_,d,uniq⟩ := old j h
      exact (uniq V jv) ▸ d.1
    exact base.1
  have iy := (read i Y).mpr ⟨(ins i).mpr (.inr rfl),.inr ⟨rfl,rfl⟩⟩
  have keep j (hj : M.mem j K) V (jv : ent j V U) :=
    (read j V).mpr ⟨(ins j).mpr (.inl hj),.inl ⟨hj,jv⟩⟩
  refine ⟨W,?_,?_⟩
  · intro j hj
    rcases (ins j).mp hj with h | rfl
    · obtain_dep ⟨V,jv,dir,_⟩ := old j h
      exact ⟨V,keep j h V jv,dir,fun _ => fn.1.2 j V _ (keep j h V jv)⟩
    exact ⟨Y,iy,base,fun _ => fn.1.2 _ Y _ iy⟩
  intro f
  constructor
  · intro acc
    constructor
    · intro j hj a ja
      obtain_dep ⟨V,jv,_⟩ := old j hj
      obtain_dep ⟨D,jd,ad⟩ := acc j ((ins j).mpr (.inl hj)) a ja
      exact ⟨V,jv,(fn.1.2 j D V jd (keep j hj V jv)) ▸ ad⟩
    intro a ia
    obtain_dep ⟨D,id',ad⟩ := acc i ((ins i).mpr (.inr rfl)) a ia
    exact (fn.1.2 i D Y id' iy) ▸ ad
  rintro ⟨acc,new⟩ j hj a ja
  rcases (ins j).mp hj with h | rfl
  · obtain_dep ⟨V,jv,av⟩ := acc j h a ja
    exact ⟨V,keep j h V jv,av⟩
  exact ⟨Y,iy,new a ja⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
