import RectangleFamily

/-! Dense checked conditions at every column of a constant product. -/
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
section
variable (I : kpair_convention_l.Interpretation M)

/-- The actual graph is finite and its entries are ground checks.
This is stronger than finite support, which permits mixed names. -/
set_predicate Pure_d / pure_m (w b P y) in M using I :=
  ⟪finite_sat_l(w,y) ∧ ∀ v ∈ y, ∃ i s, kpair_sat_l(v,i,s) ∧ ∃ p ∈ P, check_sat_l(b,p,s)⟫

set_predicate PureColumn_d / pureColumn_m (w b P F G i) in M using I :=
  ⟪∀ D V, entry_sat_l(i,D,F) → entry_sat_l(i,V,G) →
    ∀ x ∈ D, ∃ y ∈ D, Pure_d(w,b,P,y) ∧ entry_sat_l(y,x,V)⟫
end

theoremₛ pure_append (hw : M.IsOmega w) (pure' : Pure_d pairs w b P r) (hp : M.mem p P)
    (slt : Slot_d M i b t r p y) : Pure_d pairs w b P y := by
  rcases slt with ⟨s,c,⟨_,rfl⟩ | ⟨_,v,tag,add⟩⟩
  · exact pure'
  refine ⟨ZF.finite_insert_l pairs zf hw pure'.1 add,?_⟩
  intro u hu
  rcases (add u).mp hu with h | e
  · exact pure'.2 u h
  exact ⟨i,s,e.symm ▸ tag,p,hp,c⟩

variable (box : Box pairs w b δ γ W X L F G D V P Q A T t)
include box

/-- First decide the final name as a check. Strengthening the
prefix to a pure condition keeps this decision valid. -/
theoremₛ pure_step (succ : M.SuccessorOf j i)
    (ih : PureColumn_d pairs w b P F G i) : PureColumn_d pairs w b P F G j := by
  intro C J hc hh x hx
  obtain ⟨hs,it⟩ := (box.matrix.2.2.1 W F G).mp box.top
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z it.1 hc succ.predecessor_mem
  have row := it.1.stages i B R hb hr
  rcases branch Z box.omega (box.matrix.2.1 W hs).1 it succ hb hr hc hh with
      ⟨U,S,u,pick,named,next⟩ | ⟨_,rfl,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := pick_unique box.schedule.1 pick
      (box.schedule.2.1 i (box.schedule.2.2 i U S u pick))
    obtain_dep ⟨q,s,c,hq,key,_,simple⟩ := decide_entry Z row named next hx
    obtain_dep ⟨_,p,hp,cs⟩ := (check_entry_l M Z.1 (check_ind_l M zf)
      (KP.exists_pair kp) box.ca s c).mp key
    obtain_dep ⟨r,h,rp,rq⟩ := ih B R hb hr q hq
    obtain_dep ⟨v,y,tag,⟨_,_,tag',ay⟩,hy,yx⟩ := simple r h rq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨y,hy,pure_append Z box.omega rp hp ⟨s,cs,ay⟩,yx⟩
  exact ih _ _ hb hr x hx

theoremₛ pure_column (hg : M.mem α δ) : PureColumn_d pairs w b P F G α := by
  have it := ((box.matrix.2.2.1 W F G).mp box.top).2
  have sys := it.1
  let ρ := (((((Definable.nilEnv w).push w).push b).push P).push F).push G
  let φ : UnarySchema 5 := {
    code := closedₛ pureColumn_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i : φ.denote ρ i ↔ PureColumn_d pairs w b P F G i :=
    readₛ pureColumn_sat_l pairs Z.1 (ρ.push i) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (rel α).mp
  apply (sys.conditions.1.mem hg).inductionWithin (φ.denote ρ)
  · obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d zf φ.neg ρ α
    exact ⟨C,fun i => by simpa only [schema_eval,UnarySchema.neg,Formula.satisfies_neg_iff] using sep i⟩
  intro i oi _ ih
  apply (rel i).mpr
  rcases oi.classify Z.1 with nil | ⟨j,_,succ⟩ | lim
  · intro B R hb hr x hx
    have st := sys.stages i B R hb hr
    have empty : ∀ y, ¬ M.mem y x := by
      intro y hy
      obtain_dep ⟨j,v,key⟩ := (st.rows x hx).graph y hy
      exact nil j ((st.rows x hx).domain j v ⟨y,key,hy⟩)
    exact ⟨x,hx,⟨ZF.finite_empty_l pairs zf box.omega empty,
      fun v hv => (empty v hv).elim⟩,st.order.refl x hx⟩
  · exact pure_step Z box succ ((rel j).mp (ih j succ.predecessor_mem))
  intro B R hb hr x hx
  obtain_dep ⟨j,C,J,ji,hc,hj,xc⟩ := earlier Z box.omega sys it.2.1 lim hb hr hx
  obtain_dep ⟨r,rc,pur,rx⟩ := (rel j).mp (ih j ji) C J hc hj x xc
  have link := sys.links j i C J B R hc hj hb hr (lim.1.transitive.memberSubset ji)
  exact ⟨r,(of_link Z link).1 r rc,pur,(link.order r x rc xc).mpr rx⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
