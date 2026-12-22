import Formalizations.UniversalNull.DiagonalAbsolute

/-! Every clopen of the extension is decided by an old finite word set.
The assertion includes clopens presented by entirely new parameters. -/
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

omit Z Z' hw nat in
theoremₛ old_agree : CantorMass.Agree_d N₀ (ι n) (ι x) (ι y) ↔ CantorMass.Agree_d M n x y := by
  have mem {a b} : N₀.mem (ι a) (ι b) ↔ M.mem a b := image_member_l ι inj all
  refine ⟨fun h i hi => mem.symm.trans ((h (ι i) (mem.mpr hi)).trans mem),?_⟩
  intro h i hi
  obtain_dep ⟨j,hj,rfl⟩ := (all n i).mp hi
  exact mem.trans ((h j hj).trans mem.symm)

theoremₛ old_clopen (py : pow P w) {P' X' : N₀.Domain} (py' : N₀.IsPowerSetOf P' (ι w))
    (cl : Clopen_d N₀ (ι w) P' X') :
    ∃ X, Clopen_d M w P X ∧ ∀ x, M.mem x P → (N₀.mem (ι x) X' ↔ M.mem x X) := by
  obtain_dep ⟨_,i,hi,dec⟩ := cl
  obtain_dep ⟨n,hn,rfl⟩ := (all w i).mp hi
  obtainₛ U,pu := ⟪𝒫(n)⟫
  obtainₛ D,pd := ⟪𝒫(U)⟫
  have pu' := RandomCode.finite_power Z Z' ι inj all hw nat ⟨n,hn,CantorMass.refl Z n⟩ pu
  have pd' := RandomCode.finite_power Z Z' ι inj all hw nat (small_words Z hw hn pu) pd
  obtain_dep ⟨Y,words'⟩ := words Z' (ι n) X'
  obtain_dep ⟨A,_,rfl⟩ := (all D Y).mp ((pd' Y).mpr fun y h => (pu' y).mpr ((words' y).mp h).2)
  obtainₛ X,cut := ⟪x ∈ P | ∃ u ∈ A, CantorMass.agree_sat_l(n,x,u)⟫
  have mem {a b} : N₀.mem (ι a) (ι b) ↔ M.mem a b := image_member_l ι inj all
  refine ⟨X,⟨fun x h => ((cut x).mp h).1,n,hn,?_⟩,?_⟩
  · intro x hx y hy xy
    obtain_dep ⟨_,u,hu,xu⟩ := (cut x).mp hx
    exact (cut y).mpr ⟨hy,u,hu,link (flip xy) xu⟩
  intro x hx
  have xp := (py' (ι x)).mpr ((subset_iff ι inj all).mpr ((py x).mp hx))
  constructor
  · intro hit
    obtain_dep ⟨a,_,an,_,_,pa⟩ := decompose Z n x
    have aw : M.MemberSubset a w :=
      fun j h => (hw.isOrdinal kp).transitive n hn j (an j h)
    have xa := flip (patch_on pa)
    have ax := dec (ι x) hit (ι a) ((py' (ι a)).mpr ((subset_iff ι inj all).mpr aw))
      ((old_agree ι inj all).mpr xa)
    exact (cut x).mpr ⟨hx,a,mem.mp ((words' (ι a)).mpr ⟨ax,(subset_iff ι inj all).mpr an⟩),xa⟩
  intro hit
  obtain_dep ⟨_,a,ha,xa⟩ := (cut x).mp hit
  exact dec (ι a) ((words' (ι a)).mp (mem.mpr ha)).1 (ι x) xp
    ((old_agree ι inj all).mpr (flip xa))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
