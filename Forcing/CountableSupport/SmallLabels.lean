import EDStageLaw

/-! The auxiliary colour codes the conditions of a small factor. An empty stem is reserved for its top. Nonempty one-digit stems realize all codes. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Small
open Eventual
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
section
variable (M : Structure.{u})
set_predicate Pin_d / pin_m (J b t s c x) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(s,b) → Formula.satisfies_extensionalEq_iff_eq(x,t)) ∧
    (¬ Formula.satisfies_extensionalEq_iff_eq(s,b) → ∀ y, entry_sat_l(y,c,J) →
      Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    ((∀ y, ¬ entry_sat_l(y,c,J)) → Formula.satisfies_extensionalEq_iff_eq(x,t))⟫

set_predicate Decode_d / decode_m (J b t p x) in M :=
  ⟪∃ s v c, Matrix.Triple_d(p,s,v,c) ∧ Pin_d(J,b,t,s,c,x)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Projection_d / projection_m (P o A X t f) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,P,X) ∧
    (∀ x ∈ X, ∃ p ∈ P, entry_sat_l(p,x,f)) ∧ entry_sat_l(o,t,f) ∧
    ∀ p q y x z, entry_sat_l(p,y,A) → entry_sat_l(q,y,A) →
      entry_sat_l(p,x,f) → entry_sat_l(q,z,f) → Formula.satisfies_extensionalEq_iff_eq(x,z)⟫

theoremₛ pin (inj : M.IsSetInjectionFromTo pairs J X θ) (ht : M.mem t X)
    (b s c : M.Domain) : ∃ x, M.mem x X ∧ Pin_d M J b t s c x := by
  by_cases e : s = b
  · exact ⟨t,ht,fun _ => rfl,fun ne => (ne e).elim,fun _ => rfl⟩
  by_cases ok : ∃ x, ent x c J
  · obtain_dep ⟨x,xc⟩ := ok
    exact ⟨x,inj.1.input_mem_of_pairMember xc,fun h => (e h).elim,
      fun _ y yc => inj.2 x y c xc yc,fun no => (no x xc).elim⟩
  exact ⟨t,ht,fun _ => rfl,fun _ y yc => (ok ⟨y,yc⟩).elim,fun _ => rfl⟩

theoremₛ unique (left : Pin_d M J b t s c x) (right : Pin_d M J b t s c y) : x = y := by
  by_cases e : s = b
  · exact (left.1 e).trans (right.1 e).symm
  by_cases ok : ∃ a, ent a c J
  · obtain ⟨a,ac⟩ := ok
    exact (left.2.1 e a ac).trans (right.2.1 e a ac).symm
  have no : ∀ a, ¬ ent a c J := fun a ac => ok ⟨a,ac⟩
  exact (left.2.2 no).trans (right.2.2 no).symm

theoremₛ projection (hw : M.IsOmega w) (kit : Kit_d pairs w γ μ θ P o Y A H W)
    (small' : card X θ) (ht : M.mem t X) :
    ∃ f, Projection_d pairs P o A X t f := by
  obtain_dep ⟨ps,pa,ho,⟨b,empty,to'⟩,_⟩ := kit
  obtain_dep ⟨J,inj⟩ := small'
  let ρ := (((Definable.nilEnv w).push J).push b).push t
  let φ : BinarySchema 3 := {
    code := closedₛ decode_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel p x : φ.denote ρ p x ↔ Decode_d M J b t p x :=
    readₛ decode_sat_l M Z.1 ((ρ.push p).push x)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := P) (Y := X) (by
    intro p hp
    obtain_dep ⟨s,v,c,_,tag,_⟩ := unpack Z ps hp
    obtain_dep ⟨x,hx,ok⟩ := pin Z inj ht b s c
    exact ⟨x,hx,(rel p x).mpr ⟨s,v,c,tag,ok⟩⟩)
  have read {p x s v c} (tag : key p s v c) (px : ent p x f) : Pin_d M J b t s c x := by
    obtain_dep ⟨_,_,_,tag',ok⟩ := (rel p x).mp (law p x px)
    obtain ⟨rfl,rfl,rfl⟩ := triple_unique tag tag'
    exact ok
  refine ⟨f,fn,?_,?_,?_⟩
  · intro x hx
    obtain_dep ⟨c,hc,xc⟩ := inj.1.2.2 x hx
    obtain_dep ⟨u,eu,hu⟩ := hw.1.1
    obtain_dep ⟨l,sl,hl⟩ := hw.1.2 u hu
    obtainₛ s,bj := ⟪idₛ(l)⟫ using pairs
    obtain_dep ⟨_,_,v,_,vs⟩ := bj.1.1.2.2 u sl.predecessor_mem
    have ne : s ≠ b := fun eq => empty v (eq ▸ vs)
    have fs : func s l w := ⟨bj.1.1.1,bj.1.1.2.1,fun i hi =>
      (bj.1.1.2.2 i hi).imp fun y hy => ⟨(hw.isOrdinal kp).transitive l hl y hy.1,hy.2⟩⟩
    obtain_dep ⟨p,tag⟩ := triple Z s u c
    have gv : func u u μ :=
      ⟨⟨fun _ h => (eu _ h).elim,fun _ _ _ ⟨a,_,ha⟩ => (eu a ha).elim⟩,
        fun a => ⟨fun h => (eu a h).elim,fun ⟨_,z,_,hz⟩ => (eu z hz).elim⟩,fun _ h => (eu _ h).elim⟩
    have hp := Eventual.pack Z ps tag ⟨l,hl,fs⟩ hc hu gv
    obtain_dep ⟨y,_,py⟩ := fn.2.2 p hp
    exact ⟨p,hp,(read tag py).2.1 ne x xc ▸ py⟩
  · obtain_dep ⟨x,_,ox⟩ := fn.2.2 o ho
    exact (read to' ox).1 rfl ▸ ox
  intro p q y x z py qy px qz
  obtain_dep ⟨_,_,_,_,pt,_,yt⟩ := pa.2 p y py
  obtain_dep ⟨_,qt,_⟩ := Eventual.recover Z pa qy yt
  exact unique (read pt px) (read qt qz)

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
