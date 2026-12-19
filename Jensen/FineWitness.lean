import FineAssembly

/-! # Singularizing all the required ordinals at once

Take one level containing the power set of θ × κ. The Hartogs
property supplies each injection into κ, and transitivity puts its
graph inside the level. Closing under one inverse witness for a
nonempty fiber precludes a fixed point at every index ≥ κ. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o κ θ G : M.Domain}

variable {Z : M.Models ZF}

def Reads (U E : M.Domain) : Prop :=
  ∀ X, M.MemberSubset X U → Shut_d E X → ∀ G y, M.mem G X → M.mem y X →
    (∃ x, M.mem x U ∧ Rd_entry_d x y G) → ∃ x, M.mem x X ∧ Rd_entry_d x y G

theoremₛ RegularLevel.breaks (H : RegularLevel Z ω U L B W E) (read : Reads U E)
    (kb : M.mem κ β) (gu : M.mem G U)
    (inj : M.IsSetInjectionFromTo (pairs Z) G β κ) :
    M.MemberSubset β U ∧ Break_d (pairs Z) ω U B E β := by
  have bu : M.MemberSubset β U := by
    intro x xb
    obtain ⟨_,_,edge⟩ := inj.1.2.2 _ xb
    exact (rd_entry_transitive_l H.tr gu edge).1
  obtain ⟨p,fp,one⟩ := singleton_ex Z H.hw G
  have pu : M.MemberSubset p U := fun x xp => ((one x).mp xp).symm ▸ gu
  refine ⟨bu,p,κ,fp,pu,kb,?_⟩
  rintro i ib ki ⟨X,c,sub⟩
  obtain ⟨y,yk,iy⟩ := inj.1.2.2 _ ib
  obtainₛ Y, cut := ⟪z ∈ X | z ∈ U⟫
  have yu : M.MemberSubset Y U := fun z hy => ((cut _).mp hy).2
  have cl := c.2.2.2.2.inter H.top.shut cut
  have gy := (cut G).mpr ⟨c.2.1 G ((one G).mpr rfl),gu⟩
  have yy := (cut y).mpr ⟨c.1 _ (ki y yk),(rd_entry_transitive_l H.tr gu iy).2⟩
  obtain ⟨x,xy,e⟩ := read Y yu cl G y gy yy ⟨i,bu i ib,iy⟩
  obtain rfl := inj.2 _ _ _ iy e
  exact KP.mem_irrefl_d (ZF.modelsKP Z) i (sub _ ib ((cut _).mp xy).1)

/-- A cofinal supply of levels with this closure suffices. The stage
for a given cardinal pair is chosen once, before quantifying over β. -/
def CofinalLevels (Z : M.Models ZF) (ω : M.Domain) : Prop :=
  ∀ K, ∃ A U L B W E, Hierarchy Z ω A ∧ Level_d A U L B W E ∧ M.mem K U ∧ Reads U E

theoremₛ CofinalLevels.square (zfc : M.Models ZFC) (hw : M.IsOmega ω)
    (h : CofinalLevels Z ω) (ko : M.IsOrdinal κ) (wk : M.MemberSubset ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) : Holds κ θ := by
  let I := pairs Z
  obtainₛ P, cart := ⟪θ × κ⟫ using I
  obtainₛ K, pow := ⟪𝒫(P)⟫
  obtain ⟨A,U,L,B,W,E,H,level,ku,read⟩ := h K
  have good := H.good level
  apply H.square zfc hw ko wk ht.1
  intro β bt bl kb
  obtain ⟨G,inj⟩ := (ht.2 β bl.1).mp bt
  have gk : M.mem G K := by
    refine (pow G).mpr fun z zg => ?_
    obtain ⟨x,y,k⟩ := inj.1.1.1 z zg
    have e : M.PairMember I x y G := ⟨z,k,zg⟩
    exact (cart z).mpr ⟨x,ht.1.transitive _ bt _ (inj.1.input_mem_of_pairMember e),
      y,inj.1.output_mem_of_pairMember e,k⟩
  obtain ⟨bu,bad⟩ := good.breaks read kb (good.tr _ ku _ gk) inj
  exact ⟨U,bu,L,B,W,E,level,bad⟩

end InfinitaryCombinatorics.Jensen.Fine
