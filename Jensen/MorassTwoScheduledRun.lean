import MorassTwoScheduledStep

/-! # The internal recursion with prescribed successor splits

The protected part is arbitrary and can be empty. The only extra
obligation beyond the protected part concerns free successor steps.
At the terminal limit the resulting obligations refer to the union
of the actual tables, including all earlier map codes.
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
set_predicate Scheduled_d / morassTwoScheduled_m (θ G B κ P e T R z) in M using I :=
  ⟪FixedStep_d(θ,G,B,κ,P,e,R,z) ∧ ∀ h D S, Formula.satisfies_isDomain_iff(h,R) →
    ¬ h ∈ κ → kpair_sat_l(z,D,S) → Served_d(T,D,h)⟫

theoremₛ read_scheduled (Z : M.Models ZF) {l : Nat} {φ : BinarySchema l} {ρ : Env M l}
    (read : ∀ R z, φ.denote ρ R z ↔ Scheduled_d (pairs Z) θ G B κ P e T R z)
    (run : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) R h) :
    History Z θ G B R h ∧ (∀ i, M.mem i h → M.mem i κ → Cell_d R i P e) ∧
    ∀ i, M.mem i h → ¬ M.mem i κ → ∀ D S, Cell_d R i D S → Served_d T D i := by
  let I := pairs Z
  let ψ : BinarySchema 6 := {code :=
    closedₛ morassTwoFixedStep_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let σ : Env M 6 := (⟨fun _ => θ,fun _ => θ⟩ : Env M 1)
    |>.push G |>.push B |>.push κ |>.push P |>.push e
  have weak F z : ψ.denote σ F z ↔ FixedStep_d I θ G B κ P e F z :=
    readₛ morassTwoFixedStep_sat_l I Z.1 ..
  obtain ⟨hist,fixed⟩ := read_fixed Z weak (R := R) (h := h) (by
    refine ⟨run.1,?_⟩
    intro i ih z iz
    obtain ⟨F,r,u⟩ := run.2 i ih z iz
    exact ⟨F,r,(weak _ _).mpr ((read _ _).mp u).1⟩)
  refine ⟨hist,fixed,?_⟩
  rintro i ih high D S ⟨z,iz,c⟩
  obtain ⟨F,r,u⟩ := run.2 i ih z iz
  exact ((read _ _).mp u).2 i D S
    (r.isDomainOf run.1.2.2 (run.1.1.transitive _ ih)) high c

structure Protected (θ G B κ P e : M.Domain) : Prop where
  cut : M.mem κ θ
  start : ∀ ⦃i n⦄, M.mem i κ → Depth_d i n → Built_d θ G B P e n

theoremₛ Protected.build (p : Protected θ G B κ P e)
    (base : Base Z ω θ) (sys : ComparisonSystem_d θ μ B G) (jobs : Requests θ T) :
    ∃ D S, Built_d θ G B D S θ ∧ Copies_d κ P D ∧
      ∀ h, M.mem h θ → ¬ M.mem h κ → Served_d T D h := by
  let I := pairs Z
  let φ : BinarySchema 7 := {code :=
    closedₛ morassTwoScheduled_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 7 := (⟨fun _ => θ,fun _ => θ⟩ : Env M 1)
    |>.push G |>.push B |>.push κ |>.push P |>.push e |>.push T
  have read R z : φ.denote ρ R z ↔ Scheduled_d I θ G B κ P e T R z :=
    readₛ morassTwoScheduled_sat_l I Z.1 ..
  obtain ⟨R,run⟩ := ZFC.transfinite_dependent_choice_l I base.choice base.hw base.ord φ ρ (by
    intro h F ht seq
    obtain ⟨hist,fixed,_⟩ := read_scheduled Z read seq
    by_cases hk : M.mem h κ
    · obtain ⟨n,d⟩ := depth_ex Z hist.seq.1
      obtain ⟨z,c⟩ := I.total P e
      refine ⟨z,(read _ _).mpr
        ⟨⟨⟨h,P,e,n,seq.1.2.2,c,d,p.start hk d,?_⟩,fun _ _ _ => c⟩,?_⟩⟩
      · rintro i ih D S n ⟨y,iy,a⟩ _
        obtain ⟨x,ix,q⟩ := fixed i ih ((base.ord.mem p.cut).transitive _ hk _ ih)
        obtain rfl := hist.seq.2.1.2 _ _ _ ix iy
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M a q
        exact ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩
      intro j _ _ dom no
      exact (no ((dom.eq Z.1 seq.1.2.2).symm ▸ hk)).elim
    obtain ⟨n,E,V,d,step,past,did⟩ := advance_served jobs hist base sys ht
    obtain ⟨z,c⟩ := I.total E V
    refine ⟨z,(read _ _).mpr ⟨⟨⟨h,E,V,n,seq.1.2.2,c,d,step,past⟩,?_⟩,?_⟩⟩
    · intro j dom jk
      exact (hk (dom.eq Z.1 seq.1.2.2 ▸ jk)).elim
    intro j D S dom _ k
    obtain rfl := dom.eq Z.1 seq.1.2.2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c k
    exact did)
  obtain ⟨hist,fixed,did⟩ := read_scheduled Z read run
  obtain ⟨D,S,b,past⟩ := hist.at_limit base.lim
  refine ⟨D,S,b,?_,?_⟩
  · intro i ik
    have it := base.ord.transitive _ p.cut _ ik
    obtain ⟨n,d⟩ := depth_ex Z (base.ord.mem it)
    exact (past _ it _ _ _ (fixed i it ik) d).1 i (d.above (base.ord.mem (d.below Z base.lim it)))
  intro h ht hi
  obtain ⟨X,Y,n,c,d,a⟩ := hist.states _ ht
  exact (did _ ht hi _ _ c).copy Z d a.1 (past _ ht _ _ _ c d).1

end InfinitaryCombinatorics.Jensen.MorassTwo
