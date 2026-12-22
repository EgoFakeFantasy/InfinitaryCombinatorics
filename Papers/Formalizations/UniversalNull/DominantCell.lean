import Formalizations.UniversalNull.MajorityCore
import Formalizations.UniversalNull.RandomBinary

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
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
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Support Prefix RandomInput
local_alias "half" => AtMostHalf_d pairs w P
local_alias "clop" => Clopen_d M w P
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    {P' A' T' s' u' : N₀.Domain}
local_alias "mem" => image_member_l ι inj all
local_alias "pairing" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

theoremₛ positive_box (box : DyadicBox_d M w P U) : ∃ a, M.mem a U := by
  obtain ⟨n,_,a,ha,cyl⟩ := box
  exact ⟨a,(cyl _).mpr ⟨ha,agree_self n a⟩⟩

include Z Z' inj all hw py
theoremₛ expand_box (power : N₀.IsPowerSetOf P' (ι w))
    (box : DyadicBox_d M w P U) (ex : Expand_d N₀ (ι w) P' (ι U) u') :
    DyadicBox_d N₀ (ι w) P' u' := by
  obtain ⟨n,hn,a,ha,cyl⟩ := box
  obtain_dep ⟨I,cyl'⟩ := tube Z' P' (ι n) (ι a)
  have e := expand_tube Z hw py Z' ι inj all power hn cyl cyl'
  have eq := Z'.1.eq_of_same_members u' I (fun x => (ex x).trans (e x).symm)
  exact ⟨ι n,(mem).mpr hn,ι a,((checked_law Z Z' ι inj all hw py).2 P' power).1.1 _
    ((mem).mpr ha),eq.symm ▸ cyl'⟩

theoremₛ dominant_cell (rand : Full_d (pairing Z') (ι w) P' A' T')
    (hs : N₀.mem s' A') (cl : clop U)
    (inside : ∀ y, N₀.mem y s' → InTree_d N₀ (ι w) (ι U) y) :
    ∃ I, DyadicBox_d M w P I ∧ M.MemberSubset I U ∧
      ∃ I', Expand_d N₀ (ι w) P' (ι I) I' ∧
        DominatesBox_d (pairing Z') (ι w) P' I' s' := by
  have nat := (checked_law Z Z' ι inj all hw py).1
  have power := rand.2.1.1
  obtain ⟨d,hd,dec⟩ := cl.2
  obtain ⟨meas,pos⟩ := (rand.1 s').mp hs
  obtain_dep ⟨n',hn',dn,a',_,an,dom⟩ := dominant_tube Z' nat power meas pos ((mem).mpr hd)
  obtain_dep ⟨n,hn,rfl⟩ := (all w n').mp hn'
  obtainₛ D',pd := ⟪𝒫(n)⟫
  have same := RandomCode.finite_power Z Z' ι inj all hw nat ⟨n,hn,CantorMass.refl Z n⟩ pd
  obtain_dep ⟨a,ha,rfl⟩ := (all D' a').mp ((same a').mpr an)
  have ap := (py a).mpr (fun j h => (hw.isOrdinal kp).transitive n hn j ((pd a).mp ha j h))
  obtain_dep ⟨I,cyl⟩ := tube Z P n a
  obtain_dep ⟨I',cyl'⟩ := tube Z' P' (ι n) (ι a)
  have maj := dom I' cyl'
  obtain_dep ⟨y,hy',yi⟩ := dominant_hit Z' nat power maj
  refine ⟨I,⟨n,hn,a,ap,cyl⟩,?_,I',expand_tube Z hw py Z' ι inj all power hn cyl cyl',maj⟩
  intro x hx
  have ag := trim dn (link (flip ((cyl' y).mp yi).2) ((old_agree ι inj all).mpr ((cyl x).mp hx).2))
  obtain_dep ⟨z,hz,yz⟩ := inside y hy' (ι d) ((mem).mpr hd)
  obtain_dep ⟨u,hu,rfl⟩ := (all U z).mp hz
  exact dec u hu x ((cyl x).mp hx).1 ((old_agree ι inj all).mp (link (flip yz) ag))

omit Z' inj all hw py in
theoremₛ box_overlap (rand : Full_d pairs w P A T) (hs : M.mem s A) (hu : M.mem U A)
    (dom : DominatesBox_d pairs w P U s) : Cmp_d M A T A s U := by
  apply Classical.byContradiction
  intro miss
  obtainₛ W,read := ⟪x ∈ U | x ∈ s⟫
  have nul := apart_null Z rand hs hu miss (X := W) (fun x => (read x).trans and_comm)
  exact dom.1 (half_subset Z (dom.2 U ⟨W,read,nul⟩) (fun _ _ h => h))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
