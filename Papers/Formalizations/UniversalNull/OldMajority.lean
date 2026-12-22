import Formalizations.UniversalNull.BoxPartition
import Formalizations.UniversalNull.HalfDensity
import Formalizations.UniversalNull.TupleCenter

/-! A new positive random condition admits a strictly dominant old
clopen region on which all the tracks are separated. The random
condition itself need not have a ground-model code. -/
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
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)

include hw py in
theoremₛ dominant_hit (dom : DominatesBox_d pairs w P U s) :
    ∃ x, M.mem x s ∧ M.mem x U := by
  apply Classical.byContradiction
  intro no
  obtainₛ X,cut := ⟪x ∈ U | x ∈ s⟫
  have nul := CantorMass.singleton Z hw py ((py w).mpr (fun _ h => h))
    (X := X) (fun x h => (no ⟨x,((cut x).mp h).2,((cut x).mp h).1⟩).elim)
  exact dom.1 (half_subset Z (dom.2 U ⟨X,cut,nul⟩) (fun _ _ h => h))

theoremₛ dominant_mono (dom : DominatesBox_d pairs w P U v) (sub : M.MemberSubset v s) :
    DominatesBox_d pairs w P U s := by
  refine ⟨fun h => dom.1 (half_subset Z h (fun x hx _ => sub x hx)),?_⟩
  rintro t ⟨X,cut,nul⟩
  obtainₛ A,read := ⟪x ∈ t | x ∈ v⟫
  exact dom.2 t ⟨A,read,null_sub Z nul (fun x h => (cut x).mpr
    ⟨((read x).mp h).1,sub x ((read x).mp h).2⟩)⟩

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
include Z Z' inj all hw py

theoremₛ expand_tube {P' U' : N₀.Domain} (power : N₀.IsPowerSetOf P' (ι w))
    (hn : M.mem n w) (cyl : Tube_d M P n a U) (cyl' : Tube_d N₀ P' (ι n) (ι a) U') :
    RandomInput.Expand_d N₀ (ι w) P' (ι U) U' := by
  have law := checked_law Z Z' ι inj all hw py
  have dense := (law.2 P' power).1
  apply expand_unique Z' law.1 dense (clopen_tube ((mem).mpr hn) cyl')
  intro x
  by_cases hx : N₀.mem x (ι P)
  · obtain_dep ⟨u,hu,rfl⟩ := (all P x).mp hx
    rw [and_iff_right hx,cyl' _,and_iff_right (dense.1 _ hx),mem,cyl _,and_iff_right hu]
    exact (old_agree ι inj all).symm
  have su := (subset_iff ι inj all).mpr (clopen_tube hn cyl).1
  exact iff_of_false (fun h => hx (su _ h)) (fun h => hx h.1)

include fe index in
theoremₛ old_majority {P' A' T' s' : N₀.Domain}
    (random : Full_d (pairing Z') (ι w) P' A' T') (hs : N₀.mem s' A')
    (cl : Clopen_d M w P U) (inside : ∀ y, N₀.mem y s' → InTree_d N₀ (ι w) (ι U) y) :
    ∃ m I, M.mem m w ∧ Clopen_d M w P I ∧ (∃ x, M.mem x I) ∧ M.MemberSubset I U ∧
      (∀ x, M.mem x I → SeparatedTapes_d M w E J m x) ∧
      ∃ I', RandomInput.Expand_d N₀ (ι w) P' (ι I) I' ∧
        DominatesBox_d (pairing Z') (ι w) P' I' s' := by
  have nat := (checked_law Z Z' ι inj all hw py).1
  have power := random.2.1.1
  obtain_dep ⟨m',hm',v,hv,vs,sep⟩ := separate_tapes Z' nat
    (checked_finite Z Z' ι inj all fe) (check_index Z Z' ι inj all index) random hs
  obtain_dep ⟨m,hm,rfl⟩ := (all w m').mp hm'
  have sub := (random.2.1.2.2.2.1 _ hv _ hs).mp vs
  obtain_dep ⟨r,hr,bound⟩ := tracks_bound Z hw fe index hm
  obtain_dep ⟨i,hi,dec⟩ := cl.2
  obtain_dep ⟨d,hd,rd,id'⟩ := join_nat Z hw hr hi
  obtain ⟨meas,pos⟩ := (random.1 v).mp hv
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
  have agree x (hx : M.mem x I) := trim dn (link (flip ((cyl' y).mp yi).2)
    ((old_agree ι inj all).mpr ((cyl x).mp hx).2))
  refine ⟨m,I,hm,clopen_tube hn cyl,⟨a,(cyl a).mpr ⟨ap,agree_self n a⟩⟩,?_,?_,
    I',expand_tube Z hw py Z' ι inj all power hn cyl cyl',dominant_mono Z' maj sub⟩
  · intro x hx
    obtain_dep ⟨z,hz,yz⟩ := inside y (sub y hy') (ι i) ((mem).mpr hi)
    obtain_dep ⟨u,hu,rfl⟩ := (all U z).mp hz
    exact dec u hu x ((cyl x).mp hx).1 ((old_agree ι inj all).mp
      (link (flip yz) (trim ((subset_iff ι inj all).mpr id') (agree x hx))))
  intro x hx
  exact old_separated Z Z' ι inj all bound (sep y hy')
    (trim ((subset_iff ι inj all).mpr rd) (agree x hx))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
