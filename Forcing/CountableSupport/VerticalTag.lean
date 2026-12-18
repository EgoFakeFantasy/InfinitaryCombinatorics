import VerticalAccess

/-! Evaluating the copied graph using functionality in the upper extension. -/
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
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d f h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ε ξ ζ : M.Domain}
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

variable (lo : Row_stage_d M i B R b) (hi : Row_stage_d M i D V b)
    (gen : Generic_d M D V D Ω)
    {ι : (small).Domain → (large).Domain} (inc : PrefixMap Z B R D V Ω ι)
    {e : M.Domain → (large).Domain} (chk : ∀ n c, Check_d M b n c → Qval_d M D V D Ω c (e n))
    {g : (large).Domain} (vf : Qval_d M D V D Ω f g)
include lo hi gen inc chk vf

/-- The small-row pair goes to the actual ordered pair in the
top extension. Its value belongs to the graph of f. -/
theoremₛ interpret_tag (tag : Tag_d M b D V f B n p u) (gp : Ω p) :
    ∃ a y : (large).Domain, Qval_d M D V D Ω u a ∧
      KPair_d (large) a (e n) y ∧ Entry_d (large) (e n) y g := by
  obtain_dep ⟨s,c,ns,cc,force,key⟩ := tag
  have nc := check_name_l M (check_range_l M zf) lo.base cc
  have nu := nkpair_name_l M zf nc ns key
  obtain_dep ⟨x,vx⟩ := name_value_l (R := R) (z := B) (U := cut) nc
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := cut) ns
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := cut) nu
  have pair := nkpair_val_l lo.order zf inc.generic key vx vy va
  have image := image_kpair_l ι inc.full pair
  have eq := qval_unique_l (inc.names _ _ vx) (chk n c cc)
  rw [eq] at image
  exact ⟨ι a,ι y,inc.names _ _ va,image,
    (rel_force_truth_l hi.order zf gen (chk _ _ cc) (inc.names _ _ vy) vf).mp ⟨p,gp,force⟩⟩

local_alias "up" => preserves_zfc_l hi.order Z gen
local_alias "op" => kpair_interpretation_l (large) (And.left (up))
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l (up))))

/-- Extensional equality uses both halves of the table. The
second half needs functionality of the evaluated name on its
actual domain. No single row is assumed to contain the range. -/
theoremₛ copy_value (sub : Complete_d M B R D V)
    (full : ∀ n y, y ∈ e n ↔ ∃ x, M.mem x n ∧ e x = y)
    (fn : (large).IsSetFunction (op) g) (dom : (large).IsDomainOf (op) (e N) g)
    (table : Copy_d M b D V f B N r)
    (hits : ∀ n, M.mem n N → ∃ p, Ω p ∧ M.mem p B ∧ ∃ s, Value_d M b D V f n p B s) :
    Qval_d M D V D Ω r g := by
  have z := up
  obtain_dep ⟨a,va⟩ := name_value_l (R := V) (z := D) (U := Ω) (incl_name sub.1 table.1)
  suffices eq : a = g by exact eq ▸ va
  apply z.1.eq_of_same_members
  intro x
  refine (qval_mem_l hi.order zf gen (y := x) va).trans ?_
  constructor
  · rintro ⟨u,p,edge,gp,vx⟩
    obtain_dep ⟨_,n,_,tag⟩ := table.2.1 u p edge
    obtain_dep ⟨a',y,v,key,k,pair,kg⟩ := interpret_tag Z lo hi gen inc chk vf tag gp
    have eq := (qval_unique_l vx v).trans (kpair_unique_l (large) z.1 key pair)
    exact eq.symm ▸ kg
  intro xg
  obtain_dep ⟨v,y,key⟩ := fn.1 x xg
  have vy : Entry_d (large) v y g := ⟨x,key,xg⟩
  obtain_dep ⟨n,hn,rfl⟩ := (full N v).mp ((dom v).mpr ⟨y,vy⟩)
  obtain_dep ⟨p,gp,hp,choice⟩ := hits n hn
  obtain_dep ⟨u,edge,tag⟩ := table.2.2 n hn p hp choice
  obtain_dep ⟨a',y',v',key',vy'⟩ := interpret_tag Z lo hi gen inc chk vf tag gp
  have eq := fn.2 _ _ _ vy vy'
  subst y'
  have same := kpair_unique_l (large) z.1 key' key
  exact ⟨u,p,edge,gp,same ▸ v'⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
