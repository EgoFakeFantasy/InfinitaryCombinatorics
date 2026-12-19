import MorassInjectionTests

/-! # Witnesses against arbitrary candidate injections

To preserve a *least graph*, just testing its restriction to the rectangle
would miss junk entries. Either point to an offending element or exhibit
two inputs on which a function or injectivity test fails.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate InRect_d / inRect_m (β κ p) in M :=
  ⟪∃ a ∈ β, ∃ y ∈ κ, kpair_sat_l(p,a,y)⟫

set_predicate Rejects_d / rejects_m (β κ r p) in M :=
  ⟪(p ∈ r ∧ ¬ InRect_d(β,κ,p)) ∨
    (p ∈ β ∧ ¬ ∃ y ∈ κ, rd_entry0_sat_l(p,y,r)) ∨
    ∃ q ∈ r, ∃ t ∈ r, kpair_sat_l(p,q,t) ∧
      ∃ a b y z, kpair_sat_l(q,a,y) ∧ kpair_sat_l(t,b,z) ∧
        ¬ (Same_d(a,b) ↔ Same_d(y,z))⟫

theoremₛ rejection (Z : M.Models ZF)
    (bad : ¬ M.IsSetInjectionFromTo (pairs Z) r β κ) : ∃ p, Rejects_d β κ r p := by
  apply Classical.byContradiction
  intro none
  have eq {a b y z} (e : Rd_entry_d a y r) (d : Rd_entry_d b z r) :
      a = b ↔ y = z := by
    obtain ⟨q,k,m⟩ := e
    obtain ⟨t,l,n⟩ := d
    obtain ⟨p,o⟩ := (pairs Z).total q t
    exact Classical.byContradiction fun h =>
      none ⟨p,.inr (.inr ⟨q,m,t,n,o,a,b,y,z,k,l,h⟩)⟩
  have fn : Fn0_d β κ r := by
    refine ⟨fun p m => Classical.byContradiction fun n => none ⟨p,.inl ⟨m,n⟩⟩,?_,?_⟩
    · exact fun a ab => Classical.byContradiction fun h => none ⟨a,.inr (.inl ⟨ab,h⟩)⟩
    exact fun _ _ _ _ _ _ e d => (eq e d).mp rfl
  exact bad ⟨fn0_function_l (ZF.modelsKP Z) fn,fun _ _ _ e d => (eq e d).mpr rfl⟩

theoremₛ Rejects_d.excludes (a : Access Z U L X 8) (c : Chart Z ω U L X V N j)
    (bad : Rejects_d β κ r p) (px : M.mem p X)
    (rr : Rd_entry_d r s j) (bx : Rd_entry_d β x j) (ki : Rd_entry_d κ i j) :
    ¬ M.IsSetInjectionFromTo (pairs Z) s x i := by
  intro inj
  have fn := fn0_of_function_l (ZF.modelsKP Z) inj.1
  rcases bad with ⟨m,n⟩ | ⟨m,n⟩ | ⟨q,m,t,u,k,b,d,y,z,l,o,n⟩
  · obtain ⟨q,e⟩ := c.map px
    obtain ⟨u,ux,v,vi,l⟩ := fn.1 q ((c.mem e rr).mp m)
    obtain ⟨b,bβ,b'⟩ := c.pre bx ux
    obtain ⟨y,yk,y'⟩ := c.pre ki vi
    exact n ⟨b,bβ,y,yk,(c.kpair a (by decide) e b' y').mpr l⟩
  · obtain ⟨v,e⟩ := c.map px
    obtain ⟨w,wi,h⟩ := fn.2.1 v ((c.mem e bx).mp m)
    obtain ⟨y,yk,y'⟩ := c.pre ki wi
    exact n ⟨y,yk,(c.entry a (by decide) rr e y').mpr h⟩
  obtain ⟨qx,tx⟩ := a.kpair (by decide) px k
  obtain ⟨bx',yx⟩ := a.kpair (by decide) qx l
  obtain ⟨dx,zx⟩ := a.kpair (by decide) tx o
  obtain ⟨b',b₀⟩ := c.map bx'
  obtain ⟨d',d₀⟩ := c.map dx
  obtain ⟨y',y₀⟩ := c.map yx
  obtain ⟨z',z₀⟩ := c.map zx
  have e := (c.entry a (by decide) rr b₀ y₀).mp ⟨q,l,m⟩
  have h := (c.entry a (by decide) rr d₀ z₀).mp ⟨t,o,u⟩
  apply n
  change b = d ↔ y = z
  rw [c.eq b₀ d₀, c.eq y₀ z₀]
  constructor
  · rintro rfl
    exact Transitions.value_unique fn e h
  rintro rfl
  exact inj.2 _ _ _ e h

end InfinitaryCombinatorics.Jensen.Morass
