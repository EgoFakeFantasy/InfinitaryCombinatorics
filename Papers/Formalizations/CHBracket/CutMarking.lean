import Formalizations.CHBracket.CutFactors

/-!
# Coherence of the marked conditions

At the first cut this gives an order isomorphism onto the entire
initial segment. At later cuts only monotonicity and commutation with
the projections are used.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}

def source : System S C.J where
  z := T.W.zfc
  B := C.D
  R := C.V
  L := C.E
  order := C.poset
  mono := by
    intro i u j v l d h k
    obtain ⟨r,s,t,_⟩ := (C.car _).mp h
    exact (C.domain v h t).mpr (T.promote ((C.scope _).mp v) (.inr l) ((C.domain u h t).mp k))
  lift := by
    intro i u d m
    obtain ⟨r,s,t,p⟩ := (C.car _).mp m
    have i' := (C.scope _).mp u
    obtain ⟨a,g⟩ := T.first.cut i'.2 p.2.1.1
    obtain ⟨e,n,k⟩ := C.pair (T.promote T.finish i'.2 (T.product_cut i' p g))
    refine ⟨e,C.project u m n t k g,fun f l h q => ?_⟩
    obtain ⟨x,y,b,_⟩ := (C.car _).mp l
    obtain ⟨xr,ya⟩ := (C.order l n b k).mp q
    obtain ⟨z,prod,meet,c⟩ := T.product_lift T.finish i' i'.2 p g ((C.domain u l b).mp h) ya
    obtain ⟨w,j,v⟩ := C.pair prod
    exact ⟨w,j,(C.order j m v t).mpr ⟨xr,meet.2.1⟩,C.project u j l v b c⟩

theorem cut_coordinates (u : S.mem i C.J) (m : C.source.Has d) (t : KPair_d S d r s)
    (h : C.source.Cut i d e) : ∃ a, KPair_d S e r a ∧ T.first.Cut i s a := by
  have p := C.parts m t
  have i' := (C.scope _).mp u
  obtain ⟨a,g⟩ := T.first.cut i'.2 p.2.1.1
  obtain ⟨f,n,k⟩ := C.pair (T.promote T.finish i'.2 (T.product_cut i' p g))
  exact ⟨a,C.source.unique (C.project u m n t k g) h ▸ k,g⟩

def marking : Marking C.source C.target where
  H := C.H
  fn := C.fn
  mono := by
    intro d e p q dp eq de
    have m := (C.fn.bound_l dp).1
    have n := (C.fn.bound_l eq).1
    obtain ⟨r,s,t,b⟩ := (C.car _).mp m
    obtain ⟨x,y,u,c⟩ := (C.car _).mp n
    obtain ⟨rx,sy⟩ := (C.order m n t u).mp de
    exact T.hat_mono b c ((C.maps m t).mp dp) ((C.maps n u).mp eq) rx sy
  preserves := by
    intro i u d e p q dp eq h
    have m := (C.fn.bound_l dp).1
    have n := (C.fn.bound_l eq).1
    obtain ⟨r,s,t,b⟩ := (C.car _).mp m
    obtain ⟨a,k,g⟩ := C.cut_coordinates u m t h
    exact (C.cut₂ u).mpr (T.hat_cut ((C.scope _).mp u) b
      ((C.maps m t).mp dp) g ((C.maps n k).mp eq))

theorem begin_mem : S.mem κ C.J := (C.scope _).mpr T.start
theorem last_mem : S.mem T.κ₁ C.J := (C.scope _).mpr T.finish
theorem terminal : (∀ d, C.source.Has d → C.source.Level T.κ₁ d) ∧
    (∀ p, C.target.Has p → C.target.Level T.κ₁ p) := by
  constructor
  · intro d m
    obtain ⟨_,_,t,b⟩ := (C.car _).mp m
    exact ⟨m,(C.domain C.last_mem m t).mpr b⟩
  intro p hp
  apply (C.level₂ C.last_mem).mpr
  rw [T.σ_last]
  exact T.second.total hp

theorem initial_map (m : C.source.Level κ d) (t : KPair_d S d r s) : C.marking.Maps d r :=
  (C.maps m.1 t).mpr (T.hat_base ((C.domain C.begin_mem m.1 t).mp m.2))

theorem identifies : C.marking.Identifies κ := by
  constructor
  · intro p h
    have t := (C.level₂ C.begin_mem).mp h
    rw [T.σ_root] at t
    have m := (T.upper _).mpr t
    obtain ⟨a,g⟩ := T.first.cut T.start.2 m
    have d := T.product_base.mpr ⟨m,g⟩
    obtain ⟨e,n,b⟩ := C.pair (T.promote T.finish T.start.2 d)
    have l : C.source.Level κ e := ⟨n,(C.domain C.begin_mem n b).mpr d⟩
    exact ⟨e,l,C.initial_map l b⟩
  intro d e p q m n dp eq le
  obtain ⟨r,s,t,_⟩ := (C.car _).mp m.1
  obtain ⟨x,y,u,_⟩ := (C.car _).mp n.1
  obtain ⟨a,b⟩ := T.product_base.mp ((C.domain C.begin_mem m.1 t).mp m.2)
  obtain ⟨c,g⟩ := T.product_base.mp ((C.domain C.begin_mem n.1 u).mp n.2)
  have e₁ := C.marking.unique dp (C.initial_map m t)
  have e₂ := C.marking.unique eq (C.initial_map n u)
  subst p q
  have rx := (T.upper_order a c).mpr le
  exact (C.order m.1 n.1 t u).mpr ⟨rx,T.first.mono a c rx b g⟩

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
