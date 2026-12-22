import Formalizations.UniversalNull.ProfileCounts

/-! The two recurrences used for internal finite summation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}

theoremₛ size_empty (hw : M.IsOmega w) (fd : fin D) (e : ∀ j, ¬ M.mem j D) :
    size Z hw fd = 0 :=
  le_antisymm (le_of_not_gt fun h => ((size_pos fd).mp h).elim fun j hj => e j hj) (Mesh.nonneg _)

theoremₛ size_insert (hw : M.IsOmega w) (fd : fin D) (fe : fin E)
    (ins : ∀ x, M.mem x E ↔ M.mem x D ∨ x = j) (fresh : ¬ M.mem j D) :
    size Z hw fe = size Z hw fd + 1 := by
  have sub : M.MemberSubset D E := fun x h => (ins x).mpr (.inl h)
  have lt : size Z hw fd < size Z hw fe := by
    refine lt_of_le_not_ge ((size_le _ _).mpr (inc Z sub)) ?_
    exact fun h => fresh (exhaust Z hw fe sub ((size_le fe fd).mp h) j ((ins j).mpr (.inr rfl)))
  have bd : card D (size Z hw fd).val := by
    obtain ⟨f,hf⟩ := ((size_spec (Z := Z) (hw := hw) fd).2).symm zf pairs
    exact ⟨f,hf.1⟩
  obtain ⟨f,hf⟩ := (size_spec (Z := Z) (hw := hw) fe).2
  exact le_antisymm (CantorMass.trans Z ⟨f,hf.1⟩ (ZF.insert_bound_l pairs zf (Mesh.succ _) bd ins))
    (step.mp lt)

theoremₛ total_empty (p : Profile_d pairs w J f) (n : Mesh Z hw) (sub : M.MemberSubset D J)
    (fd : fin D) (e : ∀ j, ¬ M.mem j D) : total Z p n sub fd = 0 := by
  apply Mesh.ext
  refine total_eq Z p n sub fd ⟨_,?_,Mesh.self (0 : Mesh Z hw)⟩
  exact fun u => ⟨fun h => (Mesh.empty u h).elim,fun ⟨j,h,_⟩ => (e j h).elim⟩

theoremₛ total_insert (p : Profile_d pairs w J f) (n : Mesh Z hw)
    (dj : M.MemberSubset D J) (ej : M.MemberSubset E J) (hj : M.mem j J)
    (fd : fin D) (fe : fin E) (ins : ∀ x, M.mem x E ↔ M.mem x D ∨ x = j) (fresh : ¬ M.mem j D) :
    total Z p n ej fe = total Z p n dj fd + term Z p n hj := by
  obtain ⟨X,a,hx⟩ := total_spec Z p n dj fd
  obtain ⟨Y,b,hy⟩ := total_spec Z p n ej fe
  let k := term Z p n hj
  obtain ⟨T,row⟩ := ZF.exists_cartesianRow zf pairs j k.val
  apply Eq.symm
  refine sum_eq ⟨X,T,Y,hx,⟨k.cardinal,ZF.equinumerous_cartesianRow zf pairs row⟩,?_,?_,hy⟩
  · rintro u ⟨ux,ut⟩
    obtain ⟨i,hi,x,_,key⟩ := (strip_read Z p n dj a u).mp ux
    obtain ⟨y,_,key'⟩ := (row u).mp ut
    exact fresh ((kpair_injective_l M key key').1 ▸ hi)
  intro u
  rw [strip_read Z p n ej b u,strip_read Z p n dj a u,row u]
  constructor
  · rintro ⟨i,hi,x,xk,key⟩
    rcases (ins i).mp hi with h|rfl
    · exact .inl ⟨i,h,x,xk,key⟩
    exact .inr ⟨x,xk,key⟩
  rintro (⟨i,h,x,xk,key⟩|⟨x,xk,key⟩)
  · exact ⟨i,(ins i).mpr (.inl h),x,xk,key⟩
  exact ⟨j,(ins j).mpr (.inr rfl),x,xk,key⟩

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
