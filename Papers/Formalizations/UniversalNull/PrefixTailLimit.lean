import Formalizations.UniversalNull.TailComparison

/-! Stripping a fixed prefix does not increase a bound on differing
bits. Appending a fixed prefix increases it by at most its length. -/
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
variable (hw : M.IsOmega w) (py : pow P w)
include hw py

theoremₛ tail_strip (hn : M.mem n w) (hr : M.mem r w) (hx : M.mem x P) (hy : M.mem y P)
    (ax : Attach_d pairs w n a x u) (ay : Attach_d pairs w n a y v)
    (eq : TailEq_d M r u v) : TailEq_d M r x y := by
  intro i out
  by_cases hi : M.mem i w
  · have wo := hw.isOrdinal kp
    obtain_dep ⟨j,ji,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hi)
    have jr : ¬ M.mem j r := by
      intro h
      apply out
      rcases ZF.ordinalAddition_right_eq_or_mem zf pairs (wo.mem hn) (wo.mem hi) ji with e|lt
      · exact e.symm ▸ h
      exact (wo.mem hr).transitive j h i lt
    exact (ax.2 i hi j ji).symm.trans ((eq j jr).trans (ay.2 i hi j ji))
  exact iff_of_false (fun h => hi ((py x).mp hx i h)) (fun h => hi ((py y).mp hy i h))

theoremₛ tail_attach (hn : M.mem n w) (hr : M.mem r w) (sum : plus m n r)
    (hu : M.mem u P) (hv : M.mem v P)
    (ax : Attach_d pairs w n a x u) (ay : Attach_d pairs w n a y v)
    (eq : TailEq_d M r x y) : TailEq_d M m u v := by
  intro j out
  by_cases hj : M.mem j w
  · have mem := ZF.ordinalAddition_mem_iff zf pairs (value := j) ((hw.isOrdinal kp).mem hr) sum
    obtain_dep ⟨i,hi,ji⟩ := offset Z hw hn hj (fun h => out (mem.mpr (.inl h)))
    have ir : ¬ M.mem i r := fun h => out (mem.mpr (.inr ⟨i,h,ji⟩))
    exact (ax.2 i hi j ji).trans ((eq i ir).trans (ay.2 i hi j ji).symm)
  exact iff_of_false (fun h => hj ((py u).mp hu j h)) (fun h => hj ((py v).mp hv j h))

theoremₛ unary_attach (ha : M.mem a P) (hb : M.mem b P)
    (hn : M.mem n w) (sn : M.SuccessorOf n k) (hr : M.mem r w) (sum : plus m n r)
    (ux : Unary_d pairs w k x a) (uy : Unary_d pairs w k y b) (eq : TailEq_d M r x y) :
    TailEq_d M m a b := by
  obtain_dep ⟨i,_,si,ax⟩ := ux
  obtain_dep ⟨j,_,sj,ay⟩ := uy
  have ni := Z.1.eq_of_same_members i n (fun t => (si t).trans (sn t).symm)
  have nj := Z.1.eq_of_same_members j n (fun t => (sj t).trans (sn t).symm)
  exact tail_attach Z hw py hn hr sum ha hb (ni ▸ ax) (nj ▸ ay) eq

theoremₛ unary_strip (hr : M.mem r w) (hx : M.mem x P) (hy : M.mem y P)
    (ux : Unary_d pairs w k x a) (uy : Unary_d pairs w k y b) (eq : TailEq_d M r a b) :
    TailEq_d M r x y := by
  obtain_dep ⟨i,hi,si,ax⟩ := ux
  obtain_dep ⟨j,_,sj,ay⟩ := uy
  have ji := Z.1.eq_of_same_members j i (fun t => (sj t).trans (si t).symm)
  exact tail_strip Z hw py hi hr hx hy ax (ji ▸ ay) eq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
