import MorassTwoSeed

/-! # Keeping a specified seed in the internal recursion

A recursive choice below κ returns the seed itself, read only up to the
current depth. From κ onwards the ordinary Jensen step takes over. The
extra requirement is a formula of set theory, so the run exists *in* the
model, even when the model is externally ill-founded.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate FixedStep_d / morassTwoFixedStep_m (θ G B κ P e R z) in M using I :=
  ⟪BuildStep_d(θ,G,B,R,z) ∧ ∀ h, Formula.satisfies_isDomain_iff(h,R) →
    h ∈ κ → kpair_sat_l(z,P,e)⟫

theoremₛ read_fixed (Z : M.Models ZF) {l : Nat} {φ : BinarySchema l} {ρ : Env M l}
    (read : ∀ R z, φ.denote ρ R z ↔ FixedStep_d (pairs Z) θ G B κ P e R z)
    (run : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) R h) :
    History Z θ G B R h ∧ ∀ i, M.mem i h → M.mem i κ → Cell_d R i P e := by
  let I := pairs Z
  let ψ : BinarySchema 3 := {code :=
    closedₛ buildStepMorass_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let σ : Env M 3 := (⟨fun _ => θ,fun _ => θ⟩ : Env M 1) |>.push G |>.push B
  have weak F z : ψ.denote σ F z ↔ BuildStep_d I θ G B F z :=
    readₛ buildStepMorass_sat_l I Z.1 ..
  constructor
  · apply read_history Z weak
    refine ⟨run.1,?_⟩
    intro i ih z iz
    obtain ⟨F,r,u⟩ := run.2 i ih z iz
    exact ⟨F,r,(weak F z).mpr ((read F z).mp u).1⟩
  intro i ih ik
  obtain ⟨z,iz⟩ := (run.1.2.2 _).mp ih
  obtain ⟨F,r,u⟩ := run.2 i ih z iz
  have dom := r.isDomainOf run.1.2.2 (run.1.1.transitive _ ih)
  exact ⟨z,iz,((read F z).mp u).2 _ dom ik⟩

theoremₛ Seed_d.build (seed : Seed_d κ P) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (sys : ComparisonSystem_d θ μ B G)
    (zero : ∀ x, ¬ M.mem x e) (eo : M.IsOrdinal e)
    (free : ∀ i, M.mem i κ → Rd_entry_d i e B) :
    ∃ D S, Built_d θ G B D S θ ∧ Copies_d κ P D := by
  let I := pairs Z
  obtain ⟨kt,next⟩ := base.next ht
  have sub := ht.1.transitive _ kt
  let φ : BinarySchema 6 := {code :=
    closedₛ morassTwoFixedStep_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 6 := (⟨fun _ => θ,fun _ => θ⟩ : Env M 1)
    |>.push G |>.push B |>.push κ |>.push P |>.push e
  have read R z : φ.denote ρ R z ↔ FixedStep_d I θ G B κ P e R z :=
    readₛ morassTwoFixedStep_sat_l I Z.1 ..
  obtain ⟨R,run⟩ := ZFC.transfinite_dependent_choice_l I next.choice next.hw next.ord φ ρ (by
    intro h F m seq
    obtain ⟨hist,fixed⟩ := read_fixed Z read seq
    by_cases hk : M.mem h κ
    · obtain ⟨n,d⟩ := depth_ex Z hist.seq.1
      obtain ⟨z,p⟩ := I.total P e
      have b := seed.initial base sub zero eo free G hk d
      refine ⟨z,(read F z).mpr ⟨⟨h,P,e,n,seq.1.2.2,p,d,b,?_⟩,fun _ _ _ => p⟩⟩
      rintro i ih D S n ⟨y,iy,a⟩ _
      obtain ⟨x,ix,q⟩ := fixed i ih (base.ord.transitive _ hk _ ih)
      obtain rfl := hist.seq.2.1.2 _ _ _ ix iy
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M a q
      exact ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩
    obtain ⟨n,E,T,d,step,past⟩ := hist.advance next sys m
    obtain ⟨z,p⟩ := I.total E T
    refine ⟨z,(read F z).mpr ⟨⟨h,E,T,n,seq.1.2.2,p,d,step,past⟩,?_⟩⟩
    intro j dom jk
    exact (hk (dom.eq Z.1 seq.1.2.2 ▸ jk)).elim)
  obtain ⟨hist,fixed⟩ := read_fixed Z read run
  obtain ⟨D,S,b,past⟩ := hist.at_limit next.lim
  refine ⟨D,S,b,?_⟩
  intro i ik
  obtain ⟨n,d⟩ := depth_ex Z (base.ord.mem ik)
  have it := sub _ ik
  exact (past _ it _ _ _ (fixed i it ik) d).1 i (d.above (base.ord.mem (d.below Z base.lim ik)))

end InfinitaryCombinatorics.Jensen.MorassTwo
