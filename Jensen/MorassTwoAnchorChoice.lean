import MorassTwoAnchorState

/-! # Dependent choice with one distinguished horizontal map

Forget the local condition to recover the original PairSequence.
Read the new condition directly from each value of the same sequence.
The recursion and all witnesses live inside the model.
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

theoremₛ AnchorSites_d.read (Z : M.Models ZF) {n : Nat} {φ : BinarySchema n} {ρ : Env M n}
    (sat : ∀ R z, φ.denote ρ R z ↔ NextAnchor_d (pairs Z) κ B a r R z)
    (run : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) P Γ) :
    PairSequence_d (pairs Z) κ B B a Γ P ∧ AnchorSites_d B a r P := by
  let I := pairs Z
  let σ : Env M 4 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push B |>.push B |>.push a
  let ψ : BinarySchema 4 := {code :=
    closedₛ morassTwoNextPair_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have forget R z : ψ.denote σ R z ↔ NextPair_d I κ B B a R z :=
    readₛ morassTwoNextPair_sat_l I Z.1 ..
  constructor
  · apply PairSequence_d.read Z forget
    refine ⟨run.1,?_⟩
    intro h hg z hz
    obtain ⟨R,p,d⟩ := run.2 _ hg z hz
    obtain ⟨_,_,_,_,_,_,_,_,dom,code,step,_⟩ := (sat R z).mp d
    exact ⟨R,p,(forget _ _).mpr ⟨_,_,_,_,_,_,_,_,dom,code,step⟩⟩
  intro h D U i x f z p site
  have hg := site.index run.1
  obtain ⟨_,e,c⟩ := site
  obtain ⟨R,v,d⟩ := run.2 _ hg _ e
  obtain ⟨_,_,_,_,_,_,_,_,dom,code,_,state⟩ := (sat _ _).mp d
  obtain rfl := dom.eq Z.1 (v.isDomainOf run.1.2.2 (run.1.1.transitive _ hg))
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := c.eq code
  exact state

theoremₛ anchor_choice (base : Base Z ω κ) (og : M.IsOrdinal Γ)
    (step : ∀ h P, M.mem h Γ → PairRun Z κ B B P h → AnchorSites_d B a r P →
      ∃ E V j y g w q, PairRule_d (pairs Z) κ B B a P h E V j y g w q ∧
        AnchorState_d B a r h E V j y g w q) :
    ∃ P, PairSequence_d (pairs Z) κ B B a Γ P ∧ AnchorSites_d B a r P := by
  let I := pairs Z
  let ρ : Env M 4 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push B |>.push a |>.push r
  let φ : BinarySchema 4 := {code :=
    closedₛ morassTwoNextAnchor_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat R z : φ.denote ρ R z ↔ NextAnchor_d I κ B a r R z :=
    readₛ morassTwoNextAnchor_sat_l I Z.1 ..
  obtain ⟨P,run⟩ := ZFC.transfinite_dependent_choice_l I base.choice base.hw og φ ρ (by
    intro H R hg seq
    obtain ⟨pair,sites⟩ := AnchorSites_d.read Z sat seq
    obtain ⟨E,V,j,y,g,w,q,u⟩ := step H R hg pair.run sites
    obtain ⟨z,k⟩ := pair_code Z E V j y g w q
    exact ⟨z,(sat R z).mpr ⟨H,E,V,j,y,g,w,q,seq.1.2.2,k,u⟩⟩)
  exact ⟨P,AnchorSites_d.read Z sat run⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
