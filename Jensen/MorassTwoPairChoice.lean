import MorassTwoPairRun

/-! # Internal dependent choice for the common sequence

The recursive value is one ordered pair. Both projections therefore
have exactly the same restriction to every earlier interval of
indices as the corresponding part of the original recursion.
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

theoremₛ PairSequence_d.read (Z : M.Models ZF) {n : Nat} {φ : BinarySchema n} {ρ : Env M n}
    (sat : ∀ R z, φ.denote ρ R z ↔ NextPair_d (pairs Z) κ B C a R z)
    (run : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) P Γ) :
    PairSequence_d (pairs Z) κ B C a Γ P := by
  refine ⟨run.1,?_⟩
  intro h hg
  obtain ⟨z,hz⟩ := (run.1.2.2 _).mp hg
  obtain ⟨R,r,u⟩ := run.2 _ hg _ hz
  obtain ⟨_,E,V,j,y,g,w,q,d,m,top,⟨prev,lim⟩,first⟩ := (sat _ _).mp u
  obtain rfl := d.eq Z.1 (r.isDomainOf run.1.2.2 (run.1.1.transitive _ hg))
  refine ⟨E,V,j,y,g,w,q,⟨z,hz,m⟩,top,⟨?_,?_⟩,first⟩
  · rintro _ lh _ _ _ _ _ _ _ ⟨b,v,e⟩
    exact prev _ lh _ _ _ _ _ _ _ ⟨b,(r.2 _ _).mpr ⟨lh,v⟩,e⟩
  intro oh k kj
  obtain ⟨_,lh,_,_,_,_,_,_,_,⟨b,v,e⟩,ka⟩ := lim oh k kj
  exact ⟨_,lh,_,_,_,_,_,_,_,⟨b,((r.2 _ _).mp v).2,e⟩,ka⟩

theoremₛ pair_choice (base : Base Z ω κ) (og : M.IsOrdinal Γ)
    (step : ∀ h P, M.mem h Γ → PairRun Z κ B C P h →
      ∃ E V j y g w q, PairRule_d (pairs Z) κ B C a P h E V j y g w q) :
    ∃ P, PairSequence_d (pairs Z) κ B C a Γ P := by
  let I := pairs Z
  let ρ : Env M 4 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push B |>.push C |>.push a
  let φ : BinarySchema 4 := {code :=
    closedₛ morassTwoNextPair_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat R z : φ.denote ρ R z ↔ NextPair_d I κ B C a R z :=
    readₛ morassTwoNextPair_sat_l I Z.1 ..
  obtain ⟨P,run⟩ := ZFC.transfinite_dependent_choice_l I base.choice base.hw og φ ρ (by
    intro H R hg seq
    obtain ⟨E,V,j,y,g,w,q,u⟩ := step H R hg (PairSequence_d.read Z sat seq).run
    obtain ⟨z,k⟩ := pair_code Z E V j y g w q
    exact ⟨z,(sat R z).mpr ⟨H,E,V,j,y,g,w,q,seq.1.2.2,k,u⟩⟩)
  exact ⟨P,PairSequence_d.read Z sat run⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
