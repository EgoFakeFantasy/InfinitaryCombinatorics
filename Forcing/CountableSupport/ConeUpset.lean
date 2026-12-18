import ConeAntichain
import YesMetaZFC.Model.Forcing.Check.BoundedName

/-! Uniformization for a forced nonempty upward closed set of indices. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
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

variable (M : Structure.{u}) in
set_predicate Rising_d / rising_m (X E A) in M :=
  ⟪(∃ i ∈ X, i ∈ A) ∧ ∀ i ∈ X, ∀ j ∈ X, entry_sat_l(i,j,E) → i ∈ A → j ∈ A⟫

include Z in
theoremₛ named_regular (O : order D V D) (hb : M.mem b D) (A i : M.Domain) :
    Regular_d M D V D (Named_mem_d D V D b A i) := by
  refine ⟨named_mem_lower_l O,?_⟩
  intro p hp ne dense
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb i
  refine ⟨s,cs,(regular_mem_l O s A).2 p hp ne ?_⟩
  intro q qp
  obtain_dep ⟨r,rq,t,ct,hit⟩ := dense q qp
  exact ⟨r,rq,check_unique_l M Z.1 (check_ind_l M zf) b i t s ct cs ▸ hit⟩

/-- A single old index lies in the name in every generic.
The name of the upward closed set need not be a ground set. -/
theoremₛ ground_index (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (k : ord κ) (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (cc : Matrix.ChainAt_d pairs κ D V) (dir : Directed_d pairs X E κ)
    (na : Name_d M D A)
    (rising : ∀ H, Generic_d M D V D H →
      let L := extension_l M zf D V D H
      ∀ e : M.Domain → L.Domain,
        (∀ a t, Check_d M b a t → Qval_d M D V D H t (e a)) →
        (∀ a y, y ∈ e a ↔ ∃ t, M.mem t a ∧ e t = y) → Function.Injective e →
        ∀ a, Qval_d M D V D H A a → Rising_d L (e X) (e E) a) :
    ∃ j, M.mem j X ∧ ∀ p, M.mem p D → Named_mem_d D V D b A j p := by
  obtainₛ U,mem := ⟪D ∪ X⟫
  obtainₛ W,_rel,read := ⟪p, i ∈ U | named_mem_sat_l(D,V,D,b,A,i,p)⟫ using pairs
  have law p (hp : M.mem p D) i (hi : M.mem i X) :
      ent p i W ↔ Named_mem_d D V D b A i p :=
    (read p i).trans ⟨fun h => h.2.2,fun h => ⟨(mem p).mpr (.inl hp),(mem i).mpr (.inr hi),h⟩⟩
  suffices ok : Trials_d M D V X E W by
    obtain_dep ⟨j,hj,all⟩ := uniform Z k O cc dir ok
    exact ⟨j,hj,fun p hp => (law p hp j hj).mp (all p hp)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    obtain_dep ⟨H,gen,gp⟩ := internal_generic_l O enum onto hp (Matrix.nz Z hp)
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen (gen.upward p b gp hb (top p hp))
    obtain_dep ⟨a,va⟩ := name_value_l (R := V) (z := D) (U := H) na
    obtain_dep ⟨x,hx,xa⟩ := (rising H gen e chk full inj a va).1
    obtain ⟨i,hi,rfl⟩ := (full X x).mp hx
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb i
    obtain_dep ⟨q,gq,hit⟩ := (qval_mem_forcing_l O zf gen (chk i s cs) va).mpr xa
    obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
    obtain ⟨hr,ne⟩ := gen.proper r gr
    exact ⟨r,hr,rp,i,hi,(law r hr i hi).mpr
      (named_mem_lower_l O q r (gen.proper _ gq).1 ⟨hr,ne,rq⟩ ⟨s,cs,hit⟩)⟩
  · intro p hp i hi j hj ij pi
    apply (law p hp j hj).mpr
    apply Matrix.test_regular Z enum onto O (named_regular Z O hb A j) hp
    intro H gen gp
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen (gen.upward p b gp hb (top p hp))
    obtain_dep ⟨a,va⟩ := name_value_l (R := V) (z := D) (U := H) na
    obtain_dep ⟨s,cs,hit⟩ := (law p hp i hi).mp pi
    have ia := (qval_mem_forcing_l O zf gen (chk i s cs) va).mp ⟨p,gp,hit⟩
    have edge := image_entry_iff_l e inj full (KP.exists_pair kp) (preserves_zfc_l O Z gen).1
    have ja := (rising H gen e chk full inj a va).2 (e i) ((image_member_l e inj full).mpr hi)
      (e j) ((image_member_l e inj full).mpr hj) ((edge i j E).mp ij) ia
    obtain_dep ⟨t,ct,_⟩ := zf_check_l M zf hb j
    obtain_dep ⟨q,gq,yes⟩ := (qval_mem_forcing_l O zf gen (chk j t ct) va).mpr ja
    exact ⟨q,gq,t,ct,yes⟩
  · intro p hp i hi dense
    refine (law p hp i hi).mpr ((named_regular Z O hb A i).2 p hp (Matrix.nz Z hp) ?_)
    intro q qp
    obtain_dep ⟨r,hr,rq,ri⟩ := dense q qp.1 qp.2.2
    exact ⟨r,⟨hr,Matrix.nz Z hr,rq⟩,(law r hr i hi).mp ri⟩
  intro p hp q hq qp i hi pi
  exact (law q hq i hi).mpr (named_mem_lower_l O p q hp ⟨hq,Matrix.nz Z hq,qp⟩
    ((law p hp i hi).mp pi))

end Cones
end InfinitaryCombinatorics.CountableSupport
