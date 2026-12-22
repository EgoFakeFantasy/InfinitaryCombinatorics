import Formalizations.UniversalNull.ExtendTail

/-! The majority of a new random section on the interpretation of a
ground clopen set, and its transfer along a spatial automorphism. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {A₀ B₀ A₁ B₁ R₀ R₁ U₀ U₁ V₀ V₁ X₀ X₁ Y₀ Y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Majority_d / majority_m (w U s) bound in M using I₀ :=
  ⟪∀ P X, Formula.satisfies_isPowerSet_iff(P,w) → RandomInput.expand_sat_l(w,P,U,X) →
    ¬ atMostHalf_sat_l(w,P,X,s)⟫

include py in
theoremₛ majority_iff (exp : Expand_d M w P U X) :
    Majority_d pairs w U s ↔ ¬ AtMostHalf_d pairs w P X s := by
  refine ⟨fun h => h P X py exp,?_⟩
  intro no Q Y pq ey
  have eq := Z.1.eq_of_same_members Q P (fun x => (pq x).trans (py x).symm)
  subst Q
  have eq := Z.1.eq_of_same_members Y X (fun x => (ey x).trans (exp x).symm)
  subst Y
  exact no

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
include Z Z' inj all hw py in
theoremₛ carry_majorities (adm : Admissible_d pairs w P f g) (cu : Clopen_d M w P U)
    (pre : Pre_d M P f U Y) (locality : TailMap_d M w Y f)
    {A' T' H' s' t' Q' : N₀.Domain} (random : Full_d (pairing Z') (ι w) Q' A' T')
    (real : Realizes_d (pairing Z') A' T' (ι f) H') (st : Entry_d N₀ s' t' H')
    : (Majority_d (pairing Z') (ι w) (ι U) s' → Majority_d (pairing Z') (ι w) (ι Y) t') ∧
      (TailMap_d M w U g → Majority_d (pairing Z') (ι w) (ι Y) t' →
        Majority_d (pairing Z') (ι w) (ι U) s') := by
  obtain_dep ⟨_,w',P',h,hw',power,ff,ext,pull⟩ := real
  have law := checked_law Z Z' ι inj all hw py
  have eq := Z'.1.eq_of_same_members w' (ι w) (fun x => ⟨hw'.2 _ law.1.1 x,law.1.2 _ hw'.1 x⟩)
  subst w'
  have eq := Z'.1.eq_of_same_members Q' P' (fun x => (random.2.1.1 x).trans (power x).symm)
  subst Q'
  have dense := (law.2 P' power).1
  obtain_dep ⟨h',k,twin,ef,eg⟩ := extend_twin Z' law.1 power dense (check_twin Z Z' ι inj all adm.1)
  have eq := extension_unique Z' ef ext twin.1 ff
  subst h'
  obtain_dep ⟨A,B,eu,ey,ca,cb,pre'⟩ :=
    expanded_preimage Z Z' ι inj all hw py adm.1 cu pre power ff ext twin.2.2.2.1
  have small := checked_small Z Z' ι inj all hw law.1 py adm.1.2.1 adm.2.2 power twin.2.1 eg
  have cy := pre_clopen Z adm.1.1 adm.1.2.2.2.1 cu pre
  have loc := extend_tail_map Z hw py Z' ι inj all law.1 power cy adm.1.1 adm.1.2.2.2.1 locality ext ey
  obtain ⟨hs,_,rel⟩ := (pull s' t').mp st
  constructor
  · intro big
    apply (majority_iff Z' power ey).mpr
    intro no
    apply big P' A power eu
    exact pull_half Z' (swap_twin Z' twin) small cb
      (twin_pre Z' twin (fun x h => ((eu x).mp h).1) pre') loc
      (twin_pre Z' twin ((random.1 s').mp hs).1.1 rel) no
  intro back big
  have small' := checked_small Z Z' ι inj all hw law.1 py adm.1.1 adm.2.1 power twin.1 ext
  have loc' := extend_tail_map Z hw py Z' ι inj all law.1 power cu adm.1.2.1 adm.1.2.2.2.2 back eg eu
  exact (majority_iff Z' power eu).mpr (fun no => big P' B power ey
    (pull_half Z' twin small' ca pre' loc' rel no))

include Z Z' inj all hw py in
theoremₛ carry_majority (adm : Admissible_d pairs w P f g) (cu : Clopen_d M w P U)
    (pre : Pre_d M P f U Y) (locality : TailMap_d M w Y f)
    {A' T' H' s' t' Q' : N₀.Domain} (random : Full_d (pairing Z') (ι w) Q' A' T')
    (real : Realizes_d (pairing Z') A' T' (ι f) H') (st : Entry_d N₀ s' t' H')
    (big : Majority_d (pairing Z') (ι w) (ι U) s') :
    Majority_d (pairing Z') (ι w) (ι Y) t' := by
  exact (carry_majorities Z hw py Z' ι inj all adm cu pre locality random real st).1 big

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
