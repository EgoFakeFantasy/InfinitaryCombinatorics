import EscapeAxis
import GuardrailExact

/-! Editing one checked label preserves the finite graph and the exact singleton description of the row. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Escape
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
open FilterZF
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
variable (M : Structure.{u}) in
set_predicate Same_d / same_m (i p q) in M :=
  ⟪∀ k, ¬ Formula.satisfies_extensionalEq_iff_eq(k,i) →
    ∀ s, entry_sat_l(k,s,p) ↔ entry_sat_l(k,s,q)⟫

theoremₛ same (rest : M.IsRestrictionOf pairs u p j)
    (old : Row_append_d M i t r s u) (new : Row_append_d M i t r a v)
    (sp : Row_splice_d M j v p q) : Same_d M i p q := by
  intro k ne d
  have equiv : ent k d u ↔ ent k d v := by
    rw [row_append_entry_l M old,row_append_entry_l M new]
    exact ⟨fun g => Or.inl (g.resolve_right fun h => ne h.2.1),
      fun g => Or.inl (g.resolve_right fun h => ne h.2.1)⟩
  rw [row_splice_entry_l M sp,← equiv,show ent k d u ↔ M.mem k j ∧ ent k d p from rest.2 k d]
  by_cases hj : M.mem k j
  · exact ⟨fun h => Or.inl ⟨hj,h⟩,fun h => h.elim And.right And.left⟩
  exact ⟨fun h => Or.inr ⟨h,hj⟩,fun h => h.elim And.right And.left⟩

theoremₛ pure_edit (hw : M.IsOmega w) (pure' : Pure_d pairs w b P p)
    (row : Row_d M α q) (same' : Same_d M i p q)
    (hy : M.mem y P) (ca : Check_d M b y a) (ia : ent i a q) :
    Pure_d pairs w b P q := by
  obtain_dep ⟨v,key⟩ := pairs.total i a
  obtainₛ L,ins := ⟪p ∪ {v}⟫
  have sub : M.MemberSubset q L := by
    intro u hu
    apply (ins u).mpr
    obtain_dep ⟨k,s,tag⟩ := row.graph u hu
    have ks : ent k s q := ⟨u,tag,hu⟩
    by_cases eq : k = i
    · subst k
      have e := row.functional i s a ks ia
      subst s
      exact Or.inr (kpair_unique_l M Z.1 tag key)
    obtain_dep ⟨d,dd,hd⟩ := (same' k eq s).mpr ks
    exact Or.inl ((kpair_unique_l M Z.1 dd tag) ▸ hd)
  refine ⟨ZF.finite_subset_l pairs zf (ZF.finite_insert_l pairs zf hw pure'.1 ins) sub,?_⟩
  intro u hu
  rcases (ins u).mp (sub u hu) with h | eq
  · exact pure'.2 u h
  exact ⟨i,a,eq.symm ▸ key,y,hy,ca⟩

variable (ext : Extension pairs i j b t P B R C J W)
    (link : Row_link_d pairs j C J D V) (O : order D V D)
    (cw : Check_d M b Q W) (pre : Preord_d M P Q)
include ext link O cw

theoremₛ exact_edit (hp : M.mem p D) (hu : M.mem u C)
    (rest : M.IsRestrictionOf pairs u p j) (hr : M.mem r B)
    (hz : M.mem z P) (old : Matrix.Slot_d M i b t r z u)
    (hy : M.mem y P) (new : Matrix.Slot_d M i b t r y v)
    (yz : ent y z Q) (sp : Row_splice_d M j v p q)
    (ex : Exact_d M b t D V p) (same' : Same_d M i p q)
    (cy : Check_d M b y a) (ia : ent i a q) : Exact_d M b t D V q := by
  obtain_dep ⟨_,ca,_,next⟩ := ext.factor
  have hv := slot_mem Z ext.row ca next hr hy new
  have vu := (slot_order Z ext.row ca cw next hr hr hy hz new old).mpr
    ⟨ext.row.order.refl _ hr,yz⟩
  intro d hd all
  have one := all i a ia y cy
  have dp : ent d p V := by
    apply ex d hd
    intro k s ks l cl m hm tag
    by_cases eq : k = i
    · subst k
      obtain_dep ⟨s',cs,app⟩ := old
      have es := (row_append_entry_l M app i s).mp
        ((rest.2 i s).mpr ⟨ext.succ.predecessor_mem,ks⟩)
      have e := (es.resolve_left fun g =>
        KP.mem_irrefl_d kp i ((ext.row.rows _ hr).domain _ _ g)).2.2
      subst s
      have e' := check_injective_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) b l z s' cl cs
      subst l
      obtain_dep ⟨x,hx,single⟩ := slot Z ext.row ca next ext.row.base hy
      have mc := slot_mem Z ext.row ca next ext.row.base hz tag
      have xm := (slot_order Z ext.row ca cw next ext.row.base ext.row.base hy hz single tag).mpr
        ⟨ext.row.top _ ext.row.base,yz⟩
      exact O.trans _ _ _ hd (link.mem _ hx) hm (one x (link.mem _ hx) single)
        ((link.order _ _ hx mc).mpr xm)
    exact all k s ((same' k eq s).mp ks) l cl m hm tag
  exact link.splice_glb p u v q d hp rest hv vu sp hd dp
    (splice_bound Z ext link O hp hu rest hr old hy new hd dp one)

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
