import SquareTrace

/-! # Recursion on regressive order types

We first work with a row at every limit above κ. When calculating at b,
we consult the history only at the exact order type of that row. All
other inputs, including nonlimits, receive the identity initial segment. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {κ θ G H F b B C D τ r : M.Domain}

/-- A preparatory sequence above κ. The order type can exceed κ, but
must be strictly below the row index. -/
structure Regressive (Z : M.Models ZF) (κ θ G : M.Domain) : Prop where
  fn : M.IsSetFunction (pairs Z) G
  total : ∀ b, M.mem b θ → M.IsLimitOrdinal b → M.mem κ b → ∃ B, Rd_entry_d b B G
  rows : ∀ b, M.mem b θ → M.IsLimitOrdinal b → M.mem κ b → ∀ B, Rd_entry_d b B G →
    ClubIn B b ∧ (∃ τ r, M.mem τ b ∧ Or_subset_rank_d (pairs Z) B τ r) ∧
      ∀ a, Acc B b a → M.mem κ a ∧ ∀ A, Rd_entry_d a A G → Trace B a A

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Reduction_d / reduction_m (κ G F b D) in M using I :=
  ⟪(¬ (κ ∈ b ∧ Formula.satisfies_isLimitOrdinal_iff(b)) ∧
      Formula.satisfies_extensionalEq_iff_eq(D,b)) ∨
    ((κ ∈ b ∧ Formula.satisfies_isLimitOrdinal_iff(b)) ∧
      ∃ B τ r C, rd_entry0_sat_l(b,B,G) ∧ τ ∈ b ∧ Or_subset_rank_d(B,τ,r) ∧
        rd_entry0_sat_l(τ,C,F) ∧ Pull_d(B,r,C,D))⟫

private set_predicate Next_d / next_m (κ G F D) in M using I :=
  ⟪∃ b, Formula.satisfies_isDomain_iff(b,F) ∧ Reduction_d(κ,G,F,b,D)⟫
end

theoremₛ reduction_unique (Z : M.Models ZF) (data : Regressive Z κ θ G)
    (bt : M.mem b θ) (fn : M.IsSetFunction (pairs Z) F) {E}
    (d : Reduction_d (pairs Z) κ G F b D) (e : Reduction_d (pairs Z) κ G F b E) :
    D = E := by
  rcases d with ⟨no,rfl⟩|⟨yes,B,τ,r,C,bb,_,rank,tc,pull⟩
  · exact e.elim (fun g => g.2.symm) (fun g => (no g.1).elim)
  rcases e with ⟨no,_⟩|⟨_,A,σ,s,L,ba,_,rk,sl,cut⟩
  · exact (no yes).elim
  obtain rfl := data.fn.2 b B A bb ba
  obtain ⟨rfl,rfl⟩ := rank_unique Z yes.2.1 (data.rows b bt yes.2 yes.1 B bb).1.1 rank rk
  obtain rfl := fn.2 τ C L tc sl
  exact Z.1.eq_of_same_members _ _ fun x => (pull x).trans (cut x).symm

theoremₛ reduction_exists (Z : M.Models ZF) (data : Regressive Z κ θ G)
    (bt : M.mem b θ) (dom : M.IsDomainOf (pairs Z) b F) :
    ∃ D, Reduction_d (pairs Z) κ G F b D ∧ M.MemberSubset D b := by
  classical
  by_cases active : M.mem κ b ∧ M.IsLimitOrdinal b
  · obtain ⟨B,bb⟩ := data.total b bt active.2 active.1
    obtain ⟨club,⟨τ,r,tb,rank⟩,_⟩ := data.rows b bt active.2 active.1 B bb
    obtain ⟨C,tc⟩ := (dom τ).mp tb
    obtain ⟨D,pull⟩ := pull_exists Z B r C
    exact ⟨D,Or.inr ⟨active,B,τ,r,C,bb,tb,rank,tc,pull⟩,fun x xd => club.1 x ((pull x).mp xd).1⟩
  · exact ⟨b,Or.inl ⟨active,rfl⟩,fun _ h => h⟩

structure Run (Z : M.Models ZF) (κ θ G H : M.Domain) : Prop where
  fn : M.IsSetFunction (pairs Z) H
  dom : M.IsDomainOf (pairs Z) θ H
  eqn : ∀ b D, Rd_entry_d b D H → Reduction_d (pairs Z) κ G H b D

theoremₛ reduce_rows (Z : M.Models ZF) (ho : M.IsOrdinal θ)
    (data : Regressive Z κ θ G) : ∃ H, Run Z κ θ G H := by
  let I := pairs Z
  let φ : BinarySchema 2 := { code := closedₛ next_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1).push G
  have read F D : φ.denote ρ F D ↔ Next_d I κ G F D := readₛ next_sat_l I Z.1 ..
  obtainₛ P, pow := ⟪𝒫(θ)⟫
  have step F (below : M.IsSequenceInBelow I F θ P) :
      ∃ D, φ.denote ρ F D ∧ M.mem D P ∧ ∀ E, φ.denote ρ F E → E = D := by
    obtain ⟨_,b,bt,_,ff⟩ := below
    obtain ⟨D,d,sub⟩ := reduction_exists Z data bt ff.2.1
    refine ⟨D,(read F D).mpr ⟨b,ff.2.1,d⟩,
      (pow D).mpr fun x xd => ho.transitive b bt x (sub x xd),?_⟩
    intro E e
    obtain ⟨a,dom,v⟩ := (read F E).mp e
    have ab := dom.eq Z.1 ff.2.1
    exact reduction_unique Z data bt ff.1 (ab ▸ v) d
  obtain ⟨H,run⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ ho ho (Or.inl rfl)
    (fun F below => (step F below).imp fun _ h => ⟨h.1,h.2.2⟩)
    (fun F E below e => by
      obtain ⟨D,_,dp,eq⟩ := step F below
      exact (eq E e).symm ▸ dp)
  have fn := run.1.2
  refine ⟨H,fn.1,fn.2.1,?_⟩
  intro b D bd
  have bt := fn.input_mem_of_pairMember bd
  obtain ⟨F,res,rule⟩ := run.2 b bt D bd
  obtain ⟨a,dom,v⟩ := (read F D).mp rule
  have ab := dom.eq Z.1 (res.isDomainOf fn.2.1 (ho.transitive b bt))
  subst a
  rcases v with base|⟨yes,B,τ,r,C,bb,tb,rank,tc,pull⟩
  · exact Or.inl base
  · exact Or.inr ⟨yes,B,τ,r,C,bb,tb,rank,((res.2 τ C).mp tc).2,pull⟩

end InfinitaryCombinatorics.Jensen.Square
