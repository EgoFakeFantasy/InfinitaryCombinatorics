import MorassPreference

/-! # A single internal sequence of row choices

The rule is totalized on invalid histories. The conclusion records
its behavior whenever the prefix is a narrow diagram admitting an
admissible next row. A least failure argument will discharge those
conditions along the constructed sequence.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Candidate_d / rowCandidate_m (κ R S F z) in M using I :=
  ⟪∃ h w A, Formula.satisfies_isDomain_iff(h,F) ∧ kpair_sat_l(z,w,A) ∧
    Selected_d(κ,R,S,F,h,w,A)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Rule_d / rowRule_m (κ R S U F z) in M using I :=
  ⟪(∃ x ∈ U, Candidate_d(κ,R,S,F,x)) → Candidate_d(κ,R,S,F,z)⟫

theoremₛ restrict_cells (r : M.IsRestrictionOf (pairs Z) F D h) (ih : M.mem i h) :
    Cell_d F i u A ↔ Cell_d D i u A := by
  constructor
  · rintro ⟨z,m,k⟩
    exact ⟨z,((r.2 i z).mp m).2,k⟩
  rintro ⟨z,m,k⟩
  exact ⟨z,(r.2 i z).mpr ⟨ih,m⟩,k⟩

structure Schedule (Z : M.Models ZF) (κ R S D l : M.Domain) : Prop where
  ord : M.IsOrdinal l
  sub : M.MemberSubset l κ
  fn : M.IsSetFunction (pairs Z) D
  step : ∀ {h}, M.mem h l → Stage Z D h → NarrowLevels_d D h κ →
    (∃ w A, GoodRow_d κ R D h w A) → ∃ w A, Cell_d D h w A ∧ Selected_d κ R S D h w A

theoremₛ Base.schedule (base : Base Z ω κ) (R S : M.Domain) (o : M.IsOrdinal l)
    (sub : M.MemberSubset l κ) : ∃ D, Schedule Z κ R S D l := by
  let I := pairs Z
  obtain ⟨U,codes⟩ := base.codes
  let ρ : Env M 4 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push R |>.push S |>.push U
  let φ : BinarySchema 4 := {code := closedₛ rowRule_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read F z : φ.denote ρ F z ↔ Rule_d I κ R S U F z :=
    readₛ rowRule_sat_l I Z.1 ..
  have total F : ∃ z, M.mem z U ∧ φ.denote ρ F z := by
    by_cases ex : ∃ x, M.mem x U ∧ Candidate_d I κ R S F x
    · obtain ⟨x,xu,a⟩ := ex
      exact ⟨x,xu,(read _ _).mpr fun _ => a⟩
    obtain ⟨x,xu⟩ := codes.ne
    exact ⟨x,xu,(read _ _).mpr fun a => (ex a).elim⟩
  obtain ⟨D,f,rule⟩ := select_sequence Z base.choice φ ρ o total
  refine ⟨D,o,sub,f.1,?_⟩
  intro h hl ctx width ex
  obtain ⟨w,A,a⟩ := select_row S ex
  obtain ⟨z,_,hz⟩ := f.2.2 h hl
  obtain ⟨F,r,p⟩ := rule _ _ hz
  have dom := r.isDomainOf f.2.1 (o.transitive h hl)
  have same : ∀ i, M.mem i h → ∀ u C, Cell_d F i u C ↔ Cell_d D i u C :=
    fun _ ih _ _ => restrict_cells r ih
  obtain ⟨x,xu,B,k,e⟩ := codes.put ctx (sub _ hl) width a.1.2.1 a.1.1
  obtain ⟨j,v,C,jd,t,g⟩ := (read _ _).mp p
    ⟨x,xu,h,w,B,dom,k,(a.recode ctx.ord e).change same⟩
  have eq := jd.eq Z.1 dom
  subst j
  exact ⟨v,C,⟨z,hz,t⟩,g.change fun i ih u b => (same i ih u b).symm⟩

end InfinitaryCombinatorics.Jensen.Morass
