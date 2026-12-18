import VerticalRange

/-! Reflection of small sets and families of reals, including new members. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable (mat : Grid_d pairs w b δ X L) (crown : Cell_d M L S F G) (cover : Cover_d M S X Y)
include mat crown cover
variable (hd : ent i D F) (hv : ent i V G)
variable (hw : M.IsOmega w) (active : Active_d M δ b Y L)
variable (ot : ord θ) (dir : Directed_d pairs θ Y) (cc : ChainAt_d pairs θ D V)
variable (gen : Generic_d M D V D Ω) (C₀ : (large).Models ZFC)
variable (j₀ : M.Domain → (large).Domain)
variable (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (j₀ a))
variable (full : ∀ a y, y ∈ j₀ a ↔ ∃ x, M.mem x a ∧ j₀ x = y)
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))
include hd hv hw active ot dir cc gen C₀ chk full

omit hw active ot dir cc gen C₀ full in
theoremₛ appears_old (A : M.Domain) : Appears M Y L i D V Ω (j₀ A) := by
  have sys := ((mat.2.2.1 S F G).mp crown).2.1
  obtain_dep ⟨U,hu,H,K,B,R,cell,hb,hr,base⟩ :=
    base_down Z mat cover ((sys.conditions.2.2 i).mpr ⟨D,hd⟩)
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf base A
  exact ⟨U,hu,H,K,B,R,s,cell,hb,hr,ns,chk A s cs⟩

/-- Vertical reflection for a small family. A bound in the top
extension suffices, and its elements need not lie in any fixed
lower row in advance. -/
theoremₛ appears_set (size : Short_d pairs θ N)
    {A : (large).Domain} (bound : (large).CardinalLessOrEqual (op) A (j₀ N))
    (each : ∀ x, x ∈ A → Appears M Y L i D V Ω x) : Appears M Y L i D V Ω A := by
  by_cases some : ∃ x, x ∈ A
  · obtain_dep ⟨a,ha⟩ := some
    obtain_dep ⟨g,fn,ran⟩ := onto_of_size C₀ ha bound
    have found := appears_function Z mat crown cover hd hv hw active ot dir cc size gen C₀ j₀ chk full g
      fn.1 fn.2.1 (fun _ y h => each y (fn.output_mem_of_pairMember h))
    obtain_dep ⟨U,hu,H,K,B,R,cell,hb,hr,ι,inc,u,eq⟩ :=
      (appears_iff Z mat crown cover hd hv gen g).mp found
    subst g
    obtain_dep ⟨T,hit⟩ := range_in_image inc.zfc C₀ ι inc.injective inc.full ran
    exact (appears_iff Z mat crown cover hd hv gen A).mpr ⟨U,hu,H,K,B,R,cell,hb,hr,ι,inc,T,hit⟩
  have empty := ((mat.2.2.1 S F G).mp crown).2.1.empty
  have eq : A = j₀ b := C₀.1.eq_of_same_members _ _ fun y =>
    iff_of_false (fun h => some ⟨y,h⟩) (fun h => by
      obtain ⟨x,hx,_⟩ := (full b y).mp h
      exact empty x hx)
  rw [eq]
  exact appears_old Z mat crown cover hd hv j₀ chk b

theoremₛ appears_subset (size : Short_d pairs θ N) {A : (large).Domain}
    (sub : (large).MemberSubset A (j₀ N)) : Appears M Y L i D V Ω A := by
  apply appears_set Z mat crown cover hd hv hw active ot dir cc gen C₀ j₀ chk full size
    (ZF.exists_inclusionInjection (ZFC.models_zf_l C₀) (op) sub)
  intro y hy
  obtain ⟨a,_,rfl⟩ := (full N y).mp (sub y hy)
  exact appears_old Z mat crown cover hd hv j₀ chk a

/-- In particular, an entire small family of reals, including
new reals, belongs to one intermediate model. -/
theoremₛ appears_family (sw : Short_d pairs θ w) (size : Short_d pairs θ N)
    {A : (large).Domain} (bound : (large).CardinalLessOrEqual (op) A (j₀ N))
    (reals : ∀ x, x ∈ A → (large).MemberSubset x (j₀ w)) : Appears M Y L i D V Ω A :=
  appears_set Z mat crown cover hd hv hw active ot dir cc gen C₀ j₀ chk full size bound
    (fun _ h => appears_subset Z mat crown cover hd hv hw active ot dir cc gen C₀ j₀ chk full sw (reals _ h))

end Matrix
end InfinitaryCombinatorics.CountableSupport
