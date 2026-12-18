import GuardrailPetals

/-! Minimal remainders force bounded occurrence of every other coordinate. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
include Z in
theoremₛ insert_one (A x : M.Domain) : ∃ B, ∀ y, M.mem y B ↔ M.mem y A ∨ y = x := by
  obtainₛ X,one := ⟪{x,x}⟫
  obtainₛ B,un := ⟪A ∪ X⟫
  exact ⟨B,fun y => (un y).trans (or_congr Iff.rfl
    ((one y).trans ⟨fun h => h.elim id id,Or.inl⟩))⟩

theoremₛ remove (s : M.SuccessorOf n m) (h : Petal_d pairs R T n i X)
    (ix : ent i x T) (out : ¬ M.mem x R)
    (add : ∀ y, M.mem y B ↔ M.mem y R ∨ y = x) :
    ∃ Y, Petal_d pairs B T m i Y := by
  obtainₛ Y,cut := ⟪y ∈ X | y ≠ x⟫
  refine ⟨Y,ZF.delete_bound_l pairs zf s h.1 ((h.2 x).mpr ⟨ix,out⟩) cut,fun y => ?_⟩
  refine (cut y).trans ?_
  rw [h.2 y,add y]
  exact ⟨fun a => ⟨a.1.1,fun b => b.elim a.1.2 a.2⟩,
    fun a => ⟨⟨a.1,fun b => a.2 (.inl b)⟩,fun b => a.2 (.inr b)⟩⟩

/-- Each coordinate outside the common core occurs only at
boundedly many indices of the chosen cofinal family. -/
theoremₛ sparse (hw : M.IsOmega w) (reg : M.IsRegularCardinal pairs κ) (big : M.mem w κ)
    (co : Often_d M κ A) (rows : FiniteRows_d pairs w A T) :
    ∃ B R n, M.MemberSubset B A ∧ Often_d M κ B ∧ M.mem n w ∧
      (∀ i, M.mem i B → (∀ x, M.mem x R → ent i x T) ∧ ∃ X, Petal_d pairs R T n i X) ∧
      ∀ x, ¬ M.mem x R → ∃ a, M.mem a κ ∧ Stops_d M B T x a := by
  obtain_dep ⟨n,hn,⟨R,B,sub,hb,ok⟩,least⟩ := core Z hw reg big co rows
  refine ⟨B,R,n,sub,hb,hn,ok,fun x out => ?_⟩
  apply Classical.byContradiction
  intro no
  obtainₛ C,cut := ⟪i ∈ B | entry_sat_l(i,x,T)⟫
  have often : Often_d M κ C := by
    refine ⟨fun i hi => hb.1 i ((cut i).mp hi).1,fun i hi => ?_⟩
    apply Classical.byContradiction
    intro none
    exact no ⟨i,hi,fun j hj ij edge => none ⟨j,(cut j).mpr ⟨hj,edge⟩,ij⟩⟩
  obtain_dep ⟨i,hi,_⟩ := often.2 w big
  obtain ⟨ib,ix⟩ := (cut i).mp hi
  obtain_dep ⟨X,hX⟩ := (ok i ib).2
  obtain_dep ⟨m,mn,s⟩ := predecessor Z hw hn hX.1 ((hX.2 x).mpr ⟨ix,out⟩)
  obtain_dep ⟨U,add⟩ := insert_one Z R x
  apply least m mn
  refine ⟨U,C,fun j hj => sub j ((cut j).mp hj).1,often,fun j hj => ?_⟩
  obtain ⟨jb,jx⟩ := (cut j).mp hj
  obtain_dep ⟨hit,Y,hY⟩ := ok j jb
  exact ⟨fun y hy => ((add y).mp hy).elim (hit y) (fun eq => eq.symm ▸ jx),
    remove Z s hY jx out add⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
