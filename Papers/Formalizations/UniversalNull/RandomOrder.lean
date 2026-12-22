import Formalizations.UniversalNull.BorelRepresentative
import Formalizations.UniversalNull.ForestCompletion
import RestrictedRandomPoint

/-! Full random forcing in the current model. Use the *entire* family
of positive measurable representatives and all its Baire functions.
The small-family construction in RestrictedRandomDense is not needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}

open YesMetaZFC.SetTheory.Internal
open Guardrail.Prediction

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Full_d / full_m (w P D V) in M using I₀ :=
  ⟪(∀ X, X ∈ D ↔ CantorMass.meas_sat_l(w,P,X) ∧ ¬ CantorMass.null_sat_l(w,P,X)) ∧
    Guardrail.Prediction.positiveFamily_sat_l(w,P,D,V) ∧
    cond_order_sat_l(D,V,D) ∧ ccc_sat_l(w,D,V,D) ∧
    ∀ X ∈ D, entry_sat_l(X,P,V)⟫

variable (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
include hw py in
theoremₛ full_order : ∃ D V, Full_d pairs w P D V := by
  obtain_dep ⟨B,book⟩ := algebra Z w P
  obtainₛ D,cut := ⟪X ∈ B | ¬ CantorMass.null_sat_l(w,P,X)⟫ using pairs
  have read X : M.mem X D ↔ Meas_d pairs w P X ∧ ¬ Null_d pairs w P X :=
    (cut X).trans (and_congr (book X) Iff.rfl)
  obtainₛ V,graph,ord := ⟪X,Y ∈ D | X ⊆ Y⟫ using pairs
  have pos : PositiveFamily_d pairs w P D V := by
    refine ⟨py,(read P).mpr ⟨meas_open Z hw py (open_of_clopen (CantorMass.full hw P)),
        CantorMass.proper Z hw py⟩,fun X => (read X).mp,
      fun X hx Y hy => (ord X Y).trans ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩,?_⟩
    intro X hx Y hy U eq nu
    exact (read U).mpr ⟨measurable_inter Z hw py ((read X).mp hx).1 ((read Y).mp hy).1 eq,nu⟩
  obtain ⟨pre,top⟩ := positive_preorder Z pos
  exact ⟨D,V,read,pos,⟨pre.1,pre.2,fun X _ bad =>
    (KP.mem_irrefl_d kp D ((ord X D).mp bad).2.1).elim⟩,positive_ccc Z hw pos,top.2⟩

variable (random : Full_d pairs w P D V)
include hw random

theoremₛ full_tests (alpha : RandomCode.Alphabet_d pairs w E)
    (stock : ∀ f, M.mem f S → M.IsSetFunctionFromTo pairs f w w) :
    Guardrail.Random.Order_d pairs w E S D V P := by
  have pos := random.2.1
  have power := pos.1
  have inc := pos.2.2.2.1
  refine ⟨pos,?_,?_⟩
  · intro n hn X hx
    obtain ⟨mx,big⟩ := pos.2.2.1 X hx
    obtain_dep ⟨C,Y,cl,meet,ny,fixed⟩ := Guardrail.Random.fixed_prefix Z hw power hn mx.1 big
    have hy := (random.1 Y).mpr ⟨measurable_inter Z hw power mx
      (meas_open Z hw power (open_of_clopen cl)) meet,ny⟩
    exact ⟨Y,hy,(inc Y hy X hx).mpr (fun x xy => ((meet x).mp xy).1),fixed⟩
  intro f hf X hx
  obtain ⟨mx,big⟩ := pos.2.2.1 X hx
  obtain_dep ⟨k,U,Y,hk,safe,meet,ny⟩ :=
    Guardrail.Random.safe_cut Z hw power alpha (stock f hf) mx.1 big
  obtain_dep ⟨W,_,safe',_,_,mw⟩ := Guardrail.Random.safe Z hw power alpha (stock f hf) hk
  have eq := Z.1.eq_of_same_members W U fun x => (safe' x).trans (safe x).symm
  subst W
  have hy := (random.1 Y).mpr ⟨measurable_inter Z hw power mx mw meet,ny⟩
  refine ⟨Y,hy,(inc Y hy X hx).mpr (fun x xy => ((meet x).mp xy).1),k,hk,?_⟩
  intro x xy i hi ik v iv hit
  exact ((safe x).mp ((meet x).mp xy).2).2 ⟨i,hi,ik,v,iv,hit⟩

/-- The receiving model may have new reals. Its real meets the closure
of every condition of the filter, and misses every old limsup code,
including with any later choice of the colour partition. -/
theoremₛ read_full {N : Structure.{u}} (L₀ : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
    (alpha : RandomCode.Alphabet_d pairs w E) {Ω : N.Domain}
    (sub : N.MemberSubset Ω (e D)) (gen : Generic_d M D V D (fun p => N.mem (e p) Ω)) :
    ∃ x, N.MemberSubset x (e w) ∧
      (∀ Y, N.mem (e Y) Ω → ∀ n, M.mem n w →
        ∃ y, M.mem y Y ∧ CantorMass.Agree_d N (e n) x (e y)) ∧
      ∀ f, M.IsSetFunctionFromTo pairs f w w → ∀ J,
        ¬ RandomCode.Recurs_d (kpair_interpretation_l N L₀.1 (KP.exists_pair
          (ZF.modelsKP (ZFC.models_zf_l L₀)))) (e w) (e E) J (e f) x := by
  obtainₛ S,space := ⟪w ⟶ w⟫ using pairs
  have spec := full_tests Z hw random alpha (S := S) (fun f => (space f).mp)
  obtain_dep ⟨x,xw,read⟩ := Guardrail.Random.point Z L₀ e inj full hw spec sub gen
  exact ⟨x,xw,read,fun f fn => Guardrail.Random.escapes Z L₀ e inj full hw spec gen read alpha
    ((space f).mpr fn)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
