import Formalizations.UniversalNull.CoreErrors

/-! Avoiding a reinterpreted open error means that arbitrarily long
prefixes have old witnesses outside the error. A clopen test on these
witnesses puts a new real in the interpretation of a closed core. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (hw : M.IsOmega w) (py : pow P w) (nat : N₀.IsOmega (ι w)) {P' : N₀.Domain}
    (py' : N₀.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "member" => image_member_l ι inj all
local_alias "mv" => move Z Z' ι inj all hw nat
variable {A' B' C' X' Y' U' D' E' F' G' H' I' V' W' S' R' K' J' L' Q' z' o' a' b' c' g' r' s' t' x' y' : N₀.Domain}

variable (book : ClosedBook_d M w P K)

include Z Z' inj all nat book in
theoremₛ enters_core (op : Open_d M w P U) (cut : Reopen_d N₀ (ι w) P' (ι P) (ι U) U')
    (cl : Clopen_d M w P C) (a : Cores_d N₀ (ι w) P' (ι K) (ι X) X')
    (cover : ∀ y, M.mem y C → ¬ M.mem y U → M.mem y X)
    (xp : N₀.mem x' P') (out : ¬ N₀.mem x' U') {m : N₀.Domain} (hm : N₀.mem m (ι w))
    (local' : Inside_d N₀ (ι P) (ι C) m x') : N₀.mem x' X' := by
  obtainₛ T,tc := ⟪y ∈ C | y ∉ U⟫
  obtain ⟨cp,n,hn,dec⟩ := cl
  have closed : Closed_d M w P T := by
    refine ⟨fun _ h => cp _ ((tc _).mp h).1,?_⟩
    intro y yp yt
    by_cases yu : M.mem y U
    · obtain ⟨k,hk,hu⟩ := op.2 _ yu
      exact ⟨k,hk,fun z zp yz zt => ((tc _).mp zt).2 (hu _ zp yz)⟩
    exact ⟨n,hn,fun z _ yz zt => yt ((tc _).mpr
      ⟨dec z ((tc _).mp zt).1 y yp (CantorMass.flip yz),yu⟩)⟩
  refine (a _).mpr ⟨xp,ι T,(member).mpr ((book _).mpr closed),
    (image_subset_iff_l ι inj all).mpr (fun y h => (tc _).mp h |>.elim (cover y)),?_⟩
  intro k hk
  obtain ⟨l,hl,kl,ml⟩ := join_nat Z' nat hk hm
  by_contra failed
  apply out
  refine (cut _).mpr ⟨xp,l,hl,?_⟩
  intro z zp xz
  obtain ⟨y,yp,rfl⟩ := (all P _).mp zp
  apply (member).mpr
  by_contra yu
  exact failed ⟨ι y,(member).mpr ((tc _).mpr
    ⟨(member).mp (local' _ zp (trim ml xz)),yu⟩),trim kl xz⟩

include Z Z' inj all hw py nat py' book in
theoremₛ core_sandwich (op : Open_d M w P U) (cut : Reopen_d N₀ (ι w) P' (ι P) (ι U) U')
    (cl : Clopen_d M w P C) (ex : Expand_d N₀ (ι w) P' (ι C) C')
    (a : Cores_d N₀ (ι w) P' (ι K) (ι X) X') (b : Cores_d N₀ (ι w) P' (ι K) (ι Y) Y')
    (lo : ∀ y, M.mem y X → ¬ M.mem y U → M.mem y C)
    (hi : ∀ y, M.mem y C → ¬ M.mem y U → M.mem y Y) :
    ∀ x, ¬ N₀.mem x U' → (N₀.mem x X' → N₀.mem x C') ∧ (N₀.mem x C' → N₀.mem x Y') := by
  have dense := ((checked_law Z Z' ι inj all hw py).2 P' py').1
  obtain ⟨⟨sub,n,hn,dec⟩,tr⟩ := expand_clopen Z' nat dense (check_clopen ι inj all cl) ex
  intro x xu
  constructor
  · intro xx
    by_contra xc
    obtainₛ J,comp := ⟪y ∈ P | y ∉ C⟫
    obtainₛ L,miss := ⟪y ∈ P | y ∉ X⟫
    obtain ⟨L',lc⟩ := cores Z' (ι w) P' (ι K) (ι L)
    apply cores_disjoint Z ι inj all hw py book a lc (fun y yx yl => ((miss _).mp yl).2 yx) x xx
    refine enters_core Z Z' ι inj all nat book op cut (clopen_diff Z hw (CantorMass.full hw P) cl comp)
      lc (fun y yj yu => (miss _).mpr ⟨((comp _).mp yj).1,fun yx =>
        ((comp _).mp yj).2 (lo _ yx yu)⟩) ((a _).mp xx).1 xu hn ?_
    intro y yp xy
    obtain ⟨z,zp,rfl⟩ := (all P _).mp yp
    exact (member).mpr ((comp _).mpr ⟨zp,fun zc => xc (dec _ ((tr _ yp).mpr ((member).mpr zc))
      x ((a _).mp xx).1 (CantorMass.flip xy))⟩)
  · intro xc
    exact enters_core Z Z' ι inj all nat book op cut cl b hi (sub _ xc) xu hn
      (fun y yp xy => (tr _ yp).mp (dec x xc y (dense.1 _ yp) xy))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
