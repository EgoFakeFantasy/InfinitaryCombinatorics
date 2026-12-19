import MorassCofinal

/-! # Gaps in projections along marked paths

At a limit of countable cofinality the regular-height argument by
dependent choice is unavailable. Instead, ask for cofinally many
rows i along q where gaps below an image of x < q(i) are covered by
earlier marks. The test uses only maps between old rows.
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

set_predicate Covered_d / coveredPoint_m (D Q q j y) in M :=
  ⟪∃ r ∈ Q, ∃ a b, Ray_d(D,r,q,j,a,b) ∧ (Same_d(y,a) ∨ y ∈ a)⟫

set_predicate Stable_d / stablePrefix_m (D Q q i a) in M :=
  ⟪rd_entry0_sat_l(i,a,q) ∧
    ∀ j b f, rd_entry0_sat_l(j,b,q) → Map_d(D,i,j,f) → rd_entry0_sat_l(a,b,f) →
      ∀ x ∈ a, ∀ z, rd_entry0_sat_l(x,z,f) → ∀ y ∈ z,
        (∃ t, rd_entry0_sat_l(t,y,f)) ∨ Covered_d(D,Q,q,j,y)⟫

set_predicate StableMarks_d / stableMarks_m (D h Q) in M :=
  ⟪∀ q ∈ Q, ∀ l ∈ h, ∃ i ∈ h, l ∈ i ∧ ∃ a, Stable_d(D,Q,q,i,a)⟫

/-- It suffices to check one arrow cofinally often. This is useful when
the comparison rows form a proper subsequence of the diagram. -/
set_predicate Recurrent_d / recurrentMorass_m (D h Q q i a) in M :=
  ⟪rd_entry0_sat_l(i,a,q) ∧
    ∀ l ∈ h, ∃ j ∈ h, l ∈ j ∧ ∃ b f, rd_entry0_sat_l(j,b,q) ∧
      Map_d(D,i,j,f) ∧ rd_entry0_sat_l(a,b,f) ∧
      ∀ x ∈ a, ∀ z, rd_entry0_sat_l(x,z,f) → ∀ y ∈ z,
        (∃ t, rd_entry0_sat_l(t,y,f)) ∨ Covered_d(D,Q,q,j,y)⟫

set_predicate RecurrentMarks_d / recurrentMarks_m (D h Q) in M :=
  ⟪∀ q ∈ Q, ∀ l ∈ h, ∃ i ∈ h, l ∈ i ∧ ∃ a, Recurrent_d(D,h,Q,q,i,a)⟫

theoremₛ Stable_d.recurrent (s : Stable_d D Q q i a) (ctx : Limit Z D h)
    (hq : Path_d D h q) : Recurrent_d D h Q q i a := by
  refine ⟨s.1,?_⟩
  intro l lh
  obtain ⟨j,jh,ij,lj⟩ := ctx.above (hq.idx s.1) lh
  obtain ⟨b,jb⟩ := hq.get jh
  obtain ⟨f,m,e⟩ := hq.edge ij s.1 jb
  exact ⟨j,jh,lj,b,f,jb,m,e,s.2 _ _ _ jb m e⟩

theoremₛ StableMarks_d.recurrent (s : StableMarks_d D h Q)
    (ctx : Limit Z D h) (chain : Chain_d D h Q) : RecurrentMarks_d D h Q := by
  intro q mq l lh
  obtain ⟨i,ih,li,a,d⟩ := s _ mq _ lh
  exact ⟨i,ih,li,a,d.recurrent ctx (chain.2.1 _ mq)⟩

set_predicate OrderedMarks_d / orderedMarks_m (D Q) in M :=
  ⟪∀ A, Formula.satisfies_subset_iff(A,Q) → (∃ q, q ∈ A) →
    ∃ q ∈ A, ∀ r ∈ A, UnderPath_d(D,q,r)⟫

theoremₛ Covered_d.earlier (d : Covered_d D Q q j y) (ctx : Limit Z D h)
    (c : Chain_d D h Q) (hp : Path_d D h p) (hq : Path_d D h q)
    (s : Shadow_d D p q j y) :
    ∃ r, M.mem r Q ∧ Below_d D r q ∧ UnderPath_d D p r := by
  obtain ⟨r,m,_,_,u,l⟩ := d
  have hr := c.2.1 _ m
  refine ⟨r,m,u.below,?_⟩
  rcases l with rfl|l
  · exact .inl (ctx.shadow_unique hp hr hq s u.shadow)
  exact .inr (ctx.shadow_order hp hr hq s u.shadow l).below

theoremₛ Limit.pull_ray (ctx : Limit Z D h) (hp : Path_d D h p) (hq : Path_d D h q)
    (s : Ray_d D p q j y b) (ia : Rd_entry_d i a q) (m : Map_d D i j f)
    (ab : Rd_entry_d a b f) (ty : Rd_entry_d t y f) : Ray_d D p q i t a := by
  have jh := hp.idx s.1
  have ta := (ctx.strict jh m ty ab).mpr s.lt
  obtain ⟨r,hr,d⟩ := hq.prefix ctx.toStage ctx.lim ia ta
  obtain ⟨_,jz⟩ := hr.get jh
  have eq := ctx.value jh m (d.lift ctx.toStage jh m.1 jz s.2.1 m ab) ty
  have e := ctx.shadow_unique hr hp hq
    ((d.later ctx.toStage hr hq m.1 jz s.2.1).shadow) (eq.symm ▸ s.shadow)
  exact e ▸ d

theoremₛ Recurrent_d.pull (a' : Recurrent_d D h Q q i a) (ctx : Limit Z D h)
    (c : Chain_d D h Q) (hq : Path_d D h q) (hp : Path_d D h p) (hr : Path_d D h r)
    (px : Ray_d D p q i x a) (rp : Below_d D r p)
    (fresh : ∀ t, M.mem t Q → Below_d D t q → ¬ UnderPath_d D r t) :
    ∃ y, M.mem y x ∧ Ray_d D r q i y a := by
  obtain ⟨k,_,_,s⟩ := rp
  obtain ⟨j,jh,kj,b,f,jb,m,ab,test⟩ := a'.2 _ (hr.idx s.1)
  have ij := m.1
  obtain ⟨z,jz⟩ := hp.get jh
  obtain ⟨y,jy⟩ := hr.get jh
  have u := s.later ctx.toStage hr hp kj jy jz
  have v := px.later ctx.toStage hp hq ij jz jb
  have rq := u.chain v ctx.toStage hp hq
  have xz := px.lift ctx.toStage jh ij jz jb m ab
  rcases test _ px.lt _ xz _ u.lt with ⟨t,ty⟩|d
  · exact ⟨t,(ctx.strict jh m ty xz).mpr u.lt,ctx.pull_ray hr hq rq a'.1 m ab ty⟩
  obtain ⟨t,mt,tq,rt⟩ := d.earlier ctx c hr hq rq.shadow
  exact (fresh _ mt tq rt).elim

theoremₛ Stable_d.pull (a' : Stable_d D Q q i a) (ctx : Limit Z D h)
    (c : Chain_d D h Q) (hq : Path_d D h q) (hp : Path_d D h p) (hr : Path_d D h r)
    (px : Ray_d D p q i x a) (rp : Below_d D r p)
    (fresh : ∀ t, M.mem t Q → Below_d D t q → ¬ UnderPath_d D r t) :
    ∃ y, M.mem y x ∧ Ray_d D r q i y a :=
  (a'.recurrent ctx hq).pull ctx c hq hp hr px rp fresh

end InfinitaryCombinatorics.Jensen.Morass
