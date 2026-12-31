import Formalizations.CHBracket.RelativeBase
import Formalizations.CHBracket.StrongSentence

/-!
# A source and its external measure in the ambient model
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

structure Frame (κ : S.Domain) where
  zfc : S.Models ZFC
  start : Start_d S κ
  U : S.Domain
  D : S.Domain
  basic : Model_d S U ∧ Orders_d S U ∧ SameSize_d S U κ ∧ S.mem κ U
  meas : Measure_d S κ U D

structure Source (κ : S.Domain) extends Frame (S := S) κ where
  short : Short_d S U κ

theorem Source.src (W : Source (S := S) κ) : Source_d S W.U κ :=
  ⟨W.basic.1,W.basic.2.1,W.basic.2.2.1,W.basic.2.2.2,W.short⟩

theorem choose_source (z : S.Models ZFC) (h : StrongAt_d S κ)
    {A} (a : S.MemberSubset A κ) : ∃ W : Source (S := S) κ, S.mem A W.U := by
  obtain ⟨U,D,b,m,n⟩ := h.2 _ a
  exact ⟨⟨⟨z,h.1,U,D,⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1⟩,n⟩,b.2.2.2.2⟩,m⟩

namespace Frame
variable (W : Frame (S := S) κ)

abbrev zf := ZFC.models_zf_l W.zfc
abbrev kp := ZF.modelsKP W.zf
abbrev card := cardinal W.kp W.start
abbrev ord := W.card.1
abbrev tr := W.basic.1.1.1
abbrev mem := W.basic.2.2.2
abbrev orders := W.basic.2.1
abbrev internal := W.meas.1
abbrev ultrafilter := W.meas.2.1
abbrev complete := W.meas.2.2.1
abbrev amenable := W.meas.2.2.2.1
abbrev normal := W.meas.2.2.2.2

abbrev X := part S W.U ⟨κ,W.mem⟩
abbrev K : W.X.Domain := ⟨κ,W.mem⟩
abbrev theory : W.X.Models ZFCMinus := minus_of_model W.zfc.1 W.basic.1 ⟨κ,W.mem⟩
abbrev base : W.X.Models KP := ZFCMinus.models_kp_l W.theory
abbrev forget (x : W.X.Domain) : S.Domain := x.val

theorem inj : Function.Injective W.forget := fun _ _ h => Subtype.ext h

theorem full (x : W.X.Domain) (y : S.Domain) :
    S.mem y (W.forget x) ↔ ∃ z : W.X.Domain, W.X.mem z x ∧ W.forget z = y :=
  ⟨fun m => ⟨⟨_,W.tr _ x.property _ m⟩,m,rfl⟩,fun ⟨_,m,e⟩ => e ▸ m⟩

theorem separation : Sep_schema_d W.X := by
  intro n φ ρ A
  have s := W.theory.2 _ (.separation φ) ρ.free
  exact (Axioms.Schema.separation_sat_iff_d ρ φ).mp
    ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mp
      s ρ.bound) A

theorem delta {n} {φ : Formula 1 n} (h : φ.IsDelta0) (ρ : Env W.X n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l W.forget ρ) φ :=
  delta0_image_l W.forget W.inj W.full h ρ

theorem ordinal_iff (a : W.X.Domain) : W.X.IsOrdinal a ↔ S.IsOrdinal a.val := by
  let ρ : Env W.X 1 := ⟨fun _ => a,fun _ => a⟩
  exact (KP.ord0_sat_l W.base ρ .newest).symm.trans
    ((W.delta (KP.ord0_delta_l _) ρ).trans (KP.ord0_sat_l W.kp _ .newest))

theorem pair_iff (p x y : W.X.Domain) :
    KPair_d W.X p x y ↔ KPair_d S p.val x.val y.val := by
  let ρ : Env W.X 3 := ⟨![p,x,y],fun _ => p⟩
  exact (kpair0_sat_l W.base.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((W.delta (kpair0_delta_l _ _ _) ρ).trans (kpair0_sat_l W.zfc.1 _ _ _ _))

theorem entry_iff (x y f : W.X.Domain) :
    Rd_entry_d x y f ↔ Rd_entry_d x.val y.val f.val := by
  let ρ : Env W.X 3 := ⟨![x,y,f],fun _ => f⟩
  exact (rd_entry0_sat_l W.base.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((W.delta (rd_entry0_delta_l _ _ _) ρ).trans (rd_entry0_sat_l W.zfc.1 _ _ _ _))

theorem function_iff (x y f : W.X.Domain) : Fn0_d x y f ↔ Fn0_d x.val y.val f.val := by
  let ρ : Env W.X 3 := ⟨![x,y,f],fun _ => f⟩
  exact (fn0_sat_l W.base.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((W.delta (fn0_delta_l _ _ _) ρ).trans (fn0_sat_l W.zfc.1 _ _ _ _))

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
