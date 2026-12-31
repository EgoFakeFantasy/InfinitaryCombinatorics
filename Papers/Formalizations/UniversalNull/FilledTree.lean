import Formalizations.UniversalNull.ExtendedCylinder

/-! A filled cylinder in a new positive condition contained in an old
clopen tree can be chosen entirely inside the old clopen. -/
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
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
variable (hw : M.IsOmega w) (py : pow P w)

include Z Z' inj all hw py in
theoremₛ filled_tree {P' A' T' s' : N₀.Domain}
    (random : Full_d (pairing Z') (ι w) P' A' T') (hs : N₀.mem s' A')
    (cl : Clopen_d M w P U) (inside : ∀ y, N₀.mem y s' → InTree_d N₀ (ι w) (ι U) y)
    (hr : M.mem r w) :
    ∃ k n a, M.mem k w ∧ M.mem n w ∧ Filled_d (pairing Z') (ι w) (ι k) (ι n) (ι a) (ι r) s' ∧
      ∀ x, M.mem x P → Agree_d M n a x → ∀ y, M.mem y P → Unary_d pairs w k x y → M.mem y U := by
  have nat := (checked_law Z Z' ι inj all hw py).1
  have power := random.2.1.1
  obtain ⟨ms,pos⟩ := (random.1 s').mp hs
  obtain_dep ⟨d,hd,dec⟩ := cl.2
  obtain_dep ⟨l,sl,hl⟩ := nat.1.2 (ι r) ((mem).mpr hr)
  obtain_dep ⟨k',hk',n',hn',dn,a',V,an,err,dense⟩ :=
    thick_key_from Z' nat power ms pos hl ((mem).mpr hd)
  obtain_dep ⟨k,hk,rfl⟩ := (all w k').mp hk'
  obtain_dep ⟨n,hn,rfl⟩ := (all w n').mp hn'
  obtainₛ I,pi := ⟪𝒫(n)⟫
  have same := RandomCode.finite_power Z Z' ι inj all hw nat ⟨n,hn,CantorMass.refl Z n⟩ pi
  obtain_dep ⟨a,_,rfl⟩ := (all I a').mp ((same a').mpr an)
  have sub : N₀.MemberSubset (ι r) l := fun j h => (sl j).mpr (.inl h)
  refine ⟨k,n,a,hk,hn,⟨P',V,power,error_weaken Z' err sub,dense⟩,?_⟩
  have hole : ∃ t, N₀.mem t P' ∧ ¬ N₀.mem t V := by
    apply Classical.byContradiction
    intro no
    exact full_large Z' nat power sl.predecessor_mem (err.2 P' (CantorMass.full nat P')
      (fun t ht => Classical.byContradiction fun h => no ⟨t,ht,h⟩))
  obtain_dep ⟨t,ht,out⟩ := hole
  obtain_dep ⟨u,hu,tu⟩ := attach Z' nat power hn' (ι a) t
  obtain_dep ⟨v,hv,uv⟩ := unary_make Z' nat power hk' u
  have vs := dense t ht out u hu tu v hv uv
  obtain_dep ⟨y',hy',vy⟩ := inside v vs (ι d) ((mem).mpr hd)
  obtain_dep ⟨z,hz,rfl⟩ := (all U y').mp hy'
  intro x _ ax y hy xy
  have ux := trim dn (link (flip tu.1) ((old_agree ι inj all).mpr ax))
  obtain_dep ⟨j,hj,sj,uv⟩ := uv
  obtain_dep ⟨m,_,sm,xy⟩ := checked_unary Z Z' ι inj all hw xy
  have eq := sm.eq Z'.1 sj
  subst m
  have ag := attach_agree Z' nat hj ((mem).mpr hd) uv xy ux
  exact dec z hz y hy ((old_agree ι inj all).mp (link (flip vy) ag))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
