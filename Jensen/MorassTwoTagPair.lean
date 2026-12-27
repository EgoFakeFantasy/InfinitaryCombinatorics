import MorassTwoTagTable
import MorassTwoTwinGaps

/-! # Two simultaneous cofinal tracks

Write the two graphs as one internal set of labelled points. The first
track is cofinal. The second lies above it and uses the same index set.
For any stage pair, the two prescribed images force the whole level map.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate TagPair_d / morassTwoTagPair_m (G P Q a b) in M :=
  ⟪∀ i l u, Cell_d(G,i,l,u) ↔
    (Same_d(l,a) ∧ rd_entry0_sat_l(i,u,P)) ∨ (Same_d(l,b) ∧ rd_entry0_sat_l(i,u,Q))⟫

theoremₛ tag_pair (Z : M.Models ZF) (p₀ : Arrow_d J N P) (p₁ : Arrow_d J N Q)
    (a b : M.Domain) : ∃ G, TagPair_d G P Q a b := by
  obtain ⟨A,c⟩ := tagged_graph p₀ Z a
  obtain ⟨B,d⟩ := tagged_graph p₁ Z b
  obtainₛ G, both := ⟪A ∪ B⟫
  refine ⟨G,?_⟩
  intro i l x
  change Cell_d G i l x ↔ (l = a ∧ Rd_entry_d i x P) ∨ (l = b ∧ Rd_entry_d i x Q)
  rw [← c,← d]
  constructor
  · rintro ⟨t,⟨p,k,m⟩,h⟩
    rcases (both p).mp m with v|v
    · exact .inl ⟨t,⟨p,k,v⟩,h⟩
    exact .inr ⟨t,⟨p,k,v⟩,h⟩
  rintro (⟨t,⟨p,k,m⟩,h⟩|⟨t,⟨p,k,m⟩,h⟩)
  · exact ⟨t,⟨p,k,(both _).mpr (.inl m)⟩,h⟩
  exact ⟨t,⟨p,k,(both _).mpr (.inr m)⟩,h⟩

theoremₛ TwinGap_d.tagged (t₀ : TwinGap_d f x y z w) (st : Stage Z V H)
    (jh : M.mem j H) (m : Map_d V i j f) (labels : TagPair_d G P Q a b)
    (p₀ : Arrow_d J N P) (p₁ : Arrow_d J N Q)
    (ix : Rd_entry_d i x P) (jy : Rd_entry_d j y P)
    (iz : Rd_entry_d i z Q) (jw : Rd_entry_d j w Q) : TagStep_d V G i j f := by
  have ih := st.down jh m.1
  obtain ⟨_,_,ci⟩ := st.cell ih
  obtain ⟨_,_,cj⟩ := st.cell jh
  have af := st.arrow jh ci cj m
  have oa := (st.row ih ci).1
  have xy := t₀.2.2.2.1
  have zw := t₀.2.2.2.2.1
  refine ⟨m,?_,?_⟩
  · intro u v uv l
    rw [labels,labels]
    constructor
    · rintro (⟨h,r⟩|⟨h,r⟩)
      · obtain rfl := p₀.eq r ix
        exact .inl ⟨h,af.eq xy uv ▸ jy⟩
      obtain rfl := p₁.eq r iz
      exact .inr ⟨h,af.eq zw uv ▸ jw⟩
    rintro (⟨h,r⟩|⟨h,r⟩)
    · obtain rfl := p₀.eq r jy
      exact .inl ⟨h,af.inj Z oa xy uv ▸ ix⟩
    obtain rfl := p₁.eq r jw
    exact .inr ⟨h,af.inj Z oa zw uv ▸ iz⟩
  intro u gap
  rcases (t₀.2.2.2.2.2 _).mp gap with rfl|rfl
  · exact ⟨a,(labels _ _ _).mpr (.inl ⟨rfl,ix⟩)⟩
  exact ⟨b,(labels _ _ _).mpr (.inr ⟨rfl,iz⟩)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
