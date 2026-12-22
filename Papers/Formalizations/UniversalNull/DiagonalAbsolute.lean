import Formalizations.UniversalNull.DiagonalSpatial

/-! Dyadic upper bounds are absolute on old sets of words. Both directions
use internal finite cardinal comparisons, also in nonstandard models. -/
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

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
  (hw : M.IsOmega w) (nat : N₀.IsOmega (ι w))
include Z Z' inj all hw nat

variable {X' : N₀.Domain} (py : pow P w) (sub : M.MemberSubset X P)
    (trace : ∀ x, M.mem x P → (N₀.mem (ι x) X' ↔ M.mem x X))
include py sub trace

theoremₛ check_words (hm : M.mem m w) (word : Words_d M m X A) :
    Words_d N₀ (ι m) X' (ι A) := by
  intro y
  constructor
  · intro hy
    obtain_dep ⟨t,ht,rfl⟩ := (all A y).mp hy
    obtain ⟨tx,tm⟩ := (word t).mp ht
    exact ⟨(trace t (sub t tx)).mpr tx,(subset_iff ι inj all).mpr tm⟩
  rintro ⟨hy,sub⟩
  obtainₛ U,pu := ⟪𝒫(m)⟫
  have pu' := RandomCode.finite_power Z Z' ι inj all hw nat ⟨m,hm,CantorMass.refl Z m⟩ pu
  obtain_dep ⟨t,ht,rfl⟩ := (all U y).mp ((pu' y).mpr sub)
  have tm := (pu t).mp ht
  have tp := (py t).mpr fun i h => (hw.isOrdinal kp).transitive m hm i (tm i h)
  exact (image_member_l ι inj all).mpr ((word t).mpr ⟨(trace t tp).mp hy,tm⟩)

theoremₛ check_tiny (hk : M.mem k w) :
    Tiny_d (pairing Z') (ι w) (ι k) X' ↔ Tiny_d pairs w k X := by
  obtainₛ D,pd := ⟪𝒫(k)⟫
  have pd' := RandomCode.finite_power Z Z' ι inj all hw nat ⟨k,hk,CantorMass.refl Z k⟩ pd
  have fd := small_words Z hw hk pd
  have bound {m U A} (hm : M.mem m w) (pu : pow U m) (wa : Words_d M m X A) :=
    RandomCode.image_upper Z Z' ι inj all (B := U) hw nat fd
      (ZF.finite_subset_l pairs zf (small_words Z hw hm pu)
        (show M.MemberSubset A U from fun x h => (pu x).mpr ((wa x).mp h).2))
  constructor
  · intro small
    obtain_dep ⟨i,hi,after⟩ := cost_at Z' small pd'
    obtain_dep ⟨n,hn,rfl⟩ := (all w i).mp hi
    refine ⟨D,pd,n,hn,?_⟩
    intro m hm nm U A pu wa
    exact (bound hm pu wa).mp (after (ι m) ((image_member_l ι inj all).mpr hm)
      ((subset_iff ι inj all).mpr nm) (ι U) (ι A)
      (RandomCode.finite_power Z Z' ι inj all hw nat ⟨m,hm,CantorMass.refl Z m⟩ pu)
      (check_words Z Z' ι inj all hw nat py sub trace hm wa))
  intro small
  obtain_dep ⟨n,hn,after⟩ := cost_at Z small pd
  refine ⟨ι D,pd',ι n,(image_member_l ι inj all).mpr hn,?_⟩
  intro j hj nj V C pv wc
  obtain_dep ⟨m,hm,rfl⟩ := (all w j).mp hj
  obtainₛ U,pu := ⟪𝒫(m)⟫
  obtain_dep ⟨A,wa⟩ := words Z m X
  have pv' := RandomCode.finite_power Z Z' ι inj all hw nat ⟨m,hm,CantorMass.refl Z m⟩ pu
  have wc' := check_words Z Z' ι inj all hw nat py sub trace hm wa
  have eu := Z'.1.eq_of_same_members V (ι U) fun x => (pv x).trans (pv' x).symm
  have ea := Z'.1.eq_of_same_members C (ι A) fun x => (wc x).trans (wc' x).symm
  subst V C
  exact (bound hm pu wa).mpr (after m hm ((subset_iff ι inj all).mp nj) U A pu wa)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
