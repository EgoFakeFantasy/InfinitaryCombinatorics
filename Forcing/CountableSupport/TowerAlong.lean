import TowerRecursion
import YesMetaZFC.SetTheory.Card.FiniteFiber

/-! Eventual assertions over internal supports. -/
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

/-- The cofinite filter restricted to s. Its exceptions must be internally
finite even when the ambient model has nonstandard integers. -/
def Along (I : kpair_convention_l.Interpretation M) (w s : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ E, Finite_d I w E ∧ ∀ n, M.mem n s → ¬ M.mem n E → P n

local_alias "along" => Along pairs w
variable {P' Q' : M.Domain → Prop}

theoremₛ everywhere (hw : M.IsOmega w) (h : ∀ n, M.mem n s → P' n) : along s P' := by
  obtain_dep ⟨o,emp,_⟩ := hw.1.1
  exact ⟨o,ZF.finite_empty_l pairs zf hw emp,fun n hn _ => h n hn⟩

theoremₛ on_set (hw : M.IsOmega w) (s : M.Domain) : along s (fun n => M.mem n s) :=
  everywhere Z hw (fun _ => id)

theoremₛ Along.mono (h : along s P') (imp : ∀ n, P' n → Q' n) : along s Q' := by
  obtain_dep ⟨E,ef,good⟩ := h
  exact ⟨E,ef,fun n hn ne => imp n (good n hn ne)⟩

theoremₛ Along.both (hw : M.IsOmega w) (h : along s P') (k : along s Q') :
    along s (fun n => P' n ∧ Q' n) := by
  obtain_dep ⟨E,ef,good⟩ := h
  obtain_dep ⟨F,ff,other⟩ := k
  obtainₛ U,un := ⟪E ∪ F⟫
  exact ⟨U,ZF.finite_union_l pairs zf hw ef ff un, fun n hn ne =>
    ⟨good n hn (fun x => ne ((un n).mpr (.inl x))),other n hn (fun x => ne ((un n).mpr (.inr x)))⟩⟩

theoremₛ Along.restrict (hw : M.IsOmega w) (h : along s P') (sub : fe t s) : along t P' := by
  obtain_dep ⟨E,ef,good⟩ := h
  obtain_dep ⟨F,ff,inside⟩ := sub
  obtainₛ U,un := ⟪E ∪ F⟫
  exact ⟨U,ZF.finite_union_l pairs zf hw ef ff un,fun n hn ne =>
    good n ((inside n hn).resolve_right (fun x => ne ((un n).mpr (.inr x))))
      (fun x => ne ((un n).mpr (.inl x)))⟩

theoremₛ Along.live (hs : inf s) (h : along s P') : ∃ n, M.mem n s ∧ P' n := by
  obtain_dep ⟨E,ef,good⟩ := h
  apply Classical.byContradiction
  intro no
  exact hs.2 (ZF.finite_subset_l pairs zf ef fun n hn =>
    Classical.byContradiction fun ne => no ⟨n,hn,good n hn ne⟩)

theoremₛ subset_iff : fe s t ↔ along s (fun n => M.mem n t) := by
  constructor
  · rintro ⟨E,h,f⟩
    exact ⟨E,h,fun n hn ne => (f n hn).resolve_right ne⟩
  rintro ⟨E,h,f⟩
  exact ⟨E,h,fun n hn => (Classical.em (M.mem n E)).elim Or.inr fun ne => .inl (f n hn ne)⟩

theoremₛ later (hw : M.IsOmega w) (hi : M.mem i w) : along w (fun n => M.mem i n) := by
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 i hi
  refine ⟨k,⟨k,hk,self_card Z k⟩,?_⟩
  intro n hn ne
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 hn hi with eq | lt | gt
  · exact (ne ((sk n).mpr (.inr (fun x => eq ▸ Iff.rfl)))).elim
  · exact (ne ((sk n).mpr (.inl lt))).elim
  exact gt

theoremₛ omega_live (hw : M.IsOmega w) : inf w :=
  ⟨fun _ => id,fun ⟨n,hn,c⟩ => ZF.omega_not_le_finite_l pairs zf hw n hn c⟩

theoremₛ along_tail (hw : M.IsOmega w) (sub : M.MemberSubset s w) (h : along s P') :
    ∃ i, M.mem i w ∧ ∀ n, M.mem n s → ¬ M.mem n i → P' n := by
  obtain_dep ⟨E,ef,good⟩ := h
  obtainₛ A,r := ⟪n ∈ s | n ∈ E⟫
  obtain_dep ⟨i,hi,b⟩ := (fe_fin_iff_bound_l pairs zf hw
    (show M.MemberSubset A w from fun n hn => sub n ((r n).mp hn).1)).mp
    (ZF.finite_subset_l pairs zf ef (fun n hn => ((r n).mp hn).2))
  exact ⟨i,hi,fun n hn ne => good n hn fun he => ne (b n ((r n).mpr ⟨hn,he⟩))⟩

theoremₛ finite_range (hw : M.IsOmega w) (size : fin A) (sq : seq F A)
    (ran : M.IsRangeOf pairs B F) : fin B := by
  obtain_dep ⟨i,hi,cap⟩ := size
  exact ⟨i,hi,small_range Z ((hw.isOrdinal kp).mem hi) cap sq.1 sq.2 ran⟩

/-- Finitely many eventual assertions can be combined provided the
family is internally definable. This proviso matters for nonstandard U. -/
theoremₛ finite_all (hw : M.IsOmega w) (size : fin U)
    {P : M.Domain → M.Domain → Prop} {k : Nat} (φ : BinarySchema k) (ρ : Env M k)
    (rel : ∀ i n, φ.denote ρ i n ↔ P i n) (each : ∀ i, M.mem i U → along s (P i)) :
    along s (fun n => ∀ i, M.mem i U → P i n) := by
  let ψ : BinarySchema k := {code := .neg φ.code}
  have neg i n : ψ.denote ρ i n ↔ ¬ P i n := not_congr (rel i n)
  obtain_dep ⟨_,_,F,fn,read⟩ := ZF.fiber_function_l pairs zf ψ ρ U s
  obtainₛ B,ran := ⟪ranₛ(F)⟫
  obtainₛ E,un := ⟪⋃B⟫
  have small A (ha : M.mem A B) : fin A := by
    obtain_dep ⟨i,ia⟩ := (ran A).mp ha
    obtain ⟨hi,ok⟩ := (read i A).mp ia
    obtain_dep ⟨D,fd,h⟩ := each i hi
    refine ZF.finite_subset_l pairs zf fd ?_
    intro n hn
    obtain ⟨ns,bad⟩ := (ok n).mp hn
    exact Classical.byContradiction (fun ne => (neg i n).mp bad (h n ns ne))
  refine ⟨E,ZF.finite_union_family_l pairs zf hw (finite_range Z hw size ⟨fn.1,fn.2.1⟩ ran) small un,?_⟩
  intro n hn ne i hi
  obtain_dep ⟨A,_,ia⟩ := fn.2.2 i hi
  exact Classical.byContradiction fun bad => ne ((un n).mpr ⟨A,(ran A).mpr ⟨i,ia⟩,
    (((read i A).mp ia).2 n).mpr ⟨hn,(neg i n).mpr bad⟩⟩)

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
