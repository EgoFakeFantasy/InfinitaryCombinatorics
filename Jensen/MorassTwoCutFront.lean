import MorassTwoCutContinuity

/-! # Detecting permanent gaps at an intermediate level

A local gap corresponds to a strict bound upstairs seen jointly
with the endpoint. The bound need not be the least one. Testing
cofinally many sources suffices for all incoming maps.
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

set_predicate SeenBound_d / morassTwoSeenBound_m (F a b c y) in M :=
  ⟪∃ v ∈ y, JointBound_d(F,a,c,y,v) ∧ JointAt_d(F,b,c,v,y)⟫

set_predicate CofinalBounds_d / morassTwoCofinalBounds_m (F b c y) in M :=
  ⟪∀ i ∈ b, ∃ a ∈ b, i ∈ a ∧ SeenBound_d(F,a,b,c,y)⟫

theoremₛ seen_bound_iff (st : Stage Z F N) (cn : M.mem c N)
    (p₀ : Leg_d F a b m) (leg : Leg_d F b c n)
    (tx : Rd_entry_d t x m) (xy : Rd_entry_d x y n) :
    SeenBound_d F a b c y ↔ ArrowGap_d m t := by
  have bn := st.down cn leg.1
  constructor
  · rintro ⟨v,vy,h,both⟩
    obtain ⟨u,uv⟩ := both.read_below st cn vy leg xy
    exact ⟨_,tx,u,(st.strict cn leg uv xy).mpr vy,
      (joint_bound_iff st bn p₀ tx).mp ((joint_bound_image st cn p₀.1 leg xy uv).mpr h)⟩
  rintro ⟨_,e,u,ux,slot⟩
  obtain rfl := st.value bn p₀ e tx
  obtain ⟨_,_,cell,h⟩ := (st.bounds cn leg xy).1
  obtain ⟨v,uv⟩ := st.get cn leg
    ⟨_,_,cell,(st.row bn cell).1.transitive _ h _ ux⟩
  exact ⟨v,(st.strict cn leg uv xy).mp ux,
    (joint_bound_image st cn p₀.1 leg xy uv).mp ((joint_bound_iff st bn p₀ tx).mpr slot),
    _,_,_,leg,uv,xy⟩

theoremₛ permanent_iff_bounds (st : Stage Z F N) (cn : M.mem c N)
    (lim : M.IsLimitOrdinal b) (leg : Leg_d F b c n) (xy : Rd_entry_d x y n) :
    PermanentGap_d F b x ↔ CofinalBounds_d F b c y := by
  have bn := st.down cn leg.1
  have pt := (st.bounds cn leg xy).1
  constructor
  · intro gap i ib
    obtain ⟨_,ab,ia⟩ := lim.2.2 _ ib
    obtain ⟨_,_,p₀,h⟩ := st.reaches bn _ ab _ pt
    exact ⟨_,ab,ia,(seen_bound_iff st cn p₀ leg h xy).mpr (gap _ _ _ p₀ h)⟩
  intro bounds i m t first tx
  obtain ⟨_,ab,ia,seen⟩ := bounds _ first.1
  obtain ⟨_,_,p₀,h⟩ := st.reaches bn _ ab _ pt
  exact gap_from_later st bn ia first p₀ tx h ((seen_bound_iff st cn p₀ leg h xy).mp seen)

end InfinitaryCombinatorics.Jensen.MorassTwo
