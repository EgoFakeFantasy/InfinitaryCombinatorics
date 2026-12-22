import Formalizations.UniversalNull.TapeCollision
import Formalizations.UniversalNull.FiniteRequirements

/-! One refinement in the full random forcing separates all its
internally finitely many coordinates and excludes every missing key. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)

section
variable (M : Structure.{u})
set_predicate SeparatedTapes_d / separatedTapes_m (w E J m u) in M :=
  ⟪∀ c ∈ E, ∀ d ∈ E, ¬ collision_sat_l(w,J,c,d,m,u)⟫
set_predicate FreeTapes_d / freeTapes_m (w J A T s K) in M :=
  ⟪∃ m ∈ w, ∃ v ∈ A, entry_sat_l(v,s,T) ∧
    ∀ z ∈ K, ∀ c d, kpair_sat_l(z,c,d) → ∀ u ∈ v, ¬ collision_sat_l(w,J,c,d,m,u)⟫
end

theoremₛ collision_mono (sub : M.MemberSubset m n) (col : Collision_d M w J c d n u) :
    Collision_d M w J c d m u := fun i hi => col i (sub i hi)

include Z hw fe index in
theoremₛ separate_tapes (random : Full_d pairs w P A T) (hs : M.mem s A) :
    ∃ m, M.mem m w ∧ ∃ v, M.mem v A ∧ ent v s T ∧
      ∀ u, M.mem u v → SeparatedTapes_d M w E J m u := by
  obtainₛ I,ee := ⟪E × E⟫ using pairs
  obtainₛ Q,pq := ⟪𝒫(I)⟫
  obtainₛ W,read := ⟪K ∈ Q | freeTapes_sat_l(w,J,A,T,s,K)⟫
  suffices h : FreeTapes_d M w J A T s I by
    obtain_dep ⟨m,hm,v,hv,vs,ok⟩ := h
    refine ⟨m,hm,v,hv,vs,?_⟩
    intro u hu c hc d hd
    obtain_dep ⟨z,cd⟩ := (pairs).total c d
    exact ok z ((ee z).mpr ⟨c,hc,d,hd,cd⟩) c d cd u hu
  have ord := random.2.2.1
  refine finite_requirements Z hw (ZF.finite_product_l pairs zf hw fe fe ee) pq read ?_ ?_
  · intro K empty
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨o,ho,s,hs,ord.refl s hs,fun z h => (empty z h).elim⟩
  rintro K z L _ hz ⟨m,hm,v,hv,vs,ok⟩ ins
  obtain_dep ⟨c,hc,d,hd,cd⟩ := (ee z).mp hz
  obtain_dep ⟨n,hn,t,ht,tv,good⟩ := avoid_pair Z hw fe index random hc hd hv
  obtain_dep ⟨l,hl,ml,nl⟩ := join_nat Z hw hm hn
  refine ⟨l,hl,t,ht,ord.trans t v s ht hv hs tv vs,?_⟩
  intro y hy a b ab u hu bad
  rcases (ins y).mp hy with h|rfl
  · exact ok y h a b ab u (((random.2.1.2.2.2.1 t ht v hv).mp tv) u hu) (collision_mono ml bad)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab cd
  exact good u hu (collision_mono nl bad)

theoremₛ separation_stable
    (bound : ∀ c, M.mem c E → ∀ i, M.mem i m → ∀ j, Bit_d M J c i w j → M.mem j n)
    (sep : SeparatedTapes_d M w E J m u) (ag : Agree_d M n u v) :
    SeparatedTapes_d M w E J m v := by
  intro c hc d hd col
  apply sep c hc d hd
  intro i hi k l ik il
  rw [ag k (bound c hc i hi k ik),ag l (bound d hd i hi l il)]
  exact col i hi k l ik il

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
