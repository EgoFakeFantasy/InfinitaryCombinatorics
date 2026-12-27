import Formalizations.CHBracket.Play

/-!
# Reflecting the terminal condition to real vertices

Intersect the requirements from the earlier vertex pieces and from
the later target blocks inside the original ultrafilter. The two
families of intersections have different index sets. Both are small
by the chain condition and the bound on the first uncountable ordinal.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]

open HistoryBlock Family
variable {M} {η : OmegaOne}

variable [M.Prepared] [M.Replacements] [M.Levels]

namespace Game
variable (G : Game M)

theorem held {q : M.Star} {W : G.Post} {v : G.V}
    (sub : q ≤ G.p) (u : Below W q) (h : G.answersAll v W) (x) (m : x ∈ v.parts) :
    cone q ⊓ M.includeBase (cone x.1) ≤ M.H (G.pair x.2) := by
  refine order_on_cones fun r s => cone_le_of_dense fun t l => ?_
  obtain ⟨w,k,e⟩ := refine_below ((cone_mono l).trans (s.trans inf_le_left))
  have bx : cone w.base ≤ cone x.1 :=
    M.base_iff.mp ((cone_mono (k.trans l)).trans (s.trans inf_le_right))
  obtain ⟨d,dw,dx⟩ := refine_below bx
  obtain ⟨a,ad,y,hy,ay⟩ := W.cover _ (dw.trans (base_mono (e.trans sub)))
  obtain ⟨z,hz,yz,hit⟩ := h _ hy
  have same := v.unique _ m _ hz ⟨a,ad.trans dx,ay.trans yz⟩
  subst z
  have aw := ad.trans dw
  have below : w.rebase aw ≤ y :=
    (rebase_mono e aw (aw.trans (base_mono e)) le_rfl).trans
      (u.restrict hy ay (aw.trans (base_mono e)))
  exact ⟨_,(rebase_le aw).trans k,(cone_mono below).trans hit⟩

variable [HasHulls κ] [M.Basic] [M.Signals] [M.EdgeMap] [M.Logic]

theorem reflect_one {q : M.Star} {W : G.Post} {v : G.V}
    (sub : q ≤ G.p) (u : Below W q) (h : G.answersAll v W) :
    ∀ᶠ i in M.U, ∀ x ∈ v.parts, x.2 < i ∧
      cone x.1 ⊓ cone (M.sample q i) ≤ G.pair x.2 i := by
  have each (x : v.parts) : ∀ᶠ i in M.U, x.val.2 < i ∧
      cone x.val.1 ⊓ cone (M.sample q i) ≤ G.pair x.val.2 i := by
    refine (M.high x.val.2).and ?_
    let A := fun _ : Stage κ => cone x.val.1
    let D := fun i => cone (M.sample q i)
    refine (M.reflects (v := A ⊓ D) (w := G.pair x.val.2)
      (Basic.inf (M.fixed _) (Basic.cone (M.sample_good q)))
      ((edges_grid G.p G.K G.grid).row x.val.2)).mp ?_
    rw [InfHomClass.map_inf,show M.H D = _ from M.represented q,
      show M.H A = _ from M.constant_event _,inf_comm]
    exact G.held sub u h _ x.property
  obtain ⟨a,ha⟩ := boundStage M.regular (M.block_small v) (fun x => x.val.2)
  have d := (Logic.enumB (M := M)).constants (fun x : v.parts => cone x.val.1)
  have u := d.map₂ (g := (· ⊓ ·)) (Basic.cone (M.sample_good q)).repeated (Basic.inf (M := M))
  have w := (edges_grid G.p G.K G.grid).listed.subst (fun x : v.parts => x.val.2)
  have l := (u.map₂ (g := (· ≤ ·)) w (Logic.leB (M := M))).inter (M.block_small v) fun x =>
    (each x).mono fun _ e => e.2
  exact ((M.high a).and l).mono fun _ t x m => ⟨(ha ⟨x,m⟩).trans t.1,t.2 ⟨x,m⟩⟩

theorem reflect {H : Past η G.Post} {W : G.Pre}
    (r : Ready η H (G.starts η) W) (past : Past η G.V)
    (old : ∀ i, G.answersAll (past i) (H i)) {L : Stage κ → Prop} (many : ∀ᶠ i in M.U, L i) :
    ∃ v : G.V, G.attained η v ∧ (∀ i, G.linked (past i) v) ∧ ∀ x ∈ v.parts, L x.2 := by
  have : Countable (Iio η) := (pred_countable η).to_subtype
  let ok (y : P κ × Stage κ) := (cone y.1 ≤ active G.p y.2 ∧ cone y.1 ≤ G.target η y.2) ∧
    (∀ i, ∀ x ∈ (past i).parts, x.2 < y.2 ∧ cone x.1 ⊓ cone y.1 ≤ G.pair x.2 y.2) ∧ L y.2
  have dense : Block.DenseAt G.p.base Prod.fst ok := by
    intro b l
    obtain ⟨d,k,t,m,f⟩ := W.cover b l
    obtain ⟨s,u,_⟩ := r _ m
    let q := t.1.rebase f
    have hq : q ≤ G.p := (Family.rebase_le f).trans s.1
    have ht : cone q ≤ M.H (G.target η) := (cone_mono (Family.rebase_le f)).trans s.2
    have pre := M.all_countable fun i =>
      G.reflect_one hq ((u.before i).down (Family.rebase_le f)) (old i)
    obtain ⟨i,⟨⟨⟨a,sub⟩,active⟩,target⟩,e⟩ := ((((many.and (M.over_base q)).and
      (M.order.mp hq)).and ((M.read q (G.goals.good η)).mp ht)).and pre).exists
    exact ⟨(M.sample q i,i),sub.trans k,⟨cone_mono active,target⟩,e,a⟩
  obtain ⟨v,hv⟩ := Block.build dense
  exact ⟨v,fun _ h => (hv _ h).1,fun i x hx _ hy => (hv _ hy).2.1 i x hx,
    fun _ h => (hv _ h).2.2⟩

end Game
end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
