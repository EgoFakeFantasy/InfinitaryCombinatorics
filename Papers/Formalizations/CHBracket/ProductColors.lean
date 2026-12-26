import Formalizations.CHBracket.NewContinuum

/-!
# Cross edges for arbitrary subset names in the product

Keep descending on the closed coordinate while choosing distinct
possible members. The Δ-system argument on the right coordinate
then yields two members with a prescribed fresh edge.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Easton
open Set Cardinal Forcing Cubical
open scoped Classical
noncomputable section

def paint (i j : V) (n : ℕ) : Algebra := right Q (CohenEdges.paint i j n)

theorem total (i j : V) : (⨆ n, paint i j n) = ⊤ := by
  have eq : (⨆ n, CohenEdges.paint i j n) = ⊤ := Cohen.total _
  simpa only [paint,map_iSup,map_top] using congrArg (right Q) eq

theorem sym (i j : V) : paint i j = paint j i := by
  funext n
  rw [paint,paint,CohenEdges.symmetric]

theorem exclusive (i j : V) (n m : ℕ) (h : n ≠ m) :
    paint i j n ⊓ paint i j m = ⊥ := by
  rw [paint,paint,← map_inf]
  have eq : CohenEdges.paint i j n ⊓ CohenEdges.paint i j m = ⊥ := Cohen.exclusive _ n m h
  rw [eq,map_bot]

def possible (p : Closed × Q) (A : V → Algebra) := {i | cone p ⊓ A i ≠ ⊥}

theorem many (p : Closed × Q) (A : V → Algebra)
    (big : ∀ r ≤ p.1, ¬ (possible (r,p.2) A).Countable) :
    ∃ u : OmegaOne → Closed, Antitone u ∧ ∃ s : OmegaOne → Q × V,
      (∀ i, u i ≤ p.1 ∧ (s i).1 ≤ p.2 ∧ cone (u i,(s i).1) ≤ A (s i).2) ∧
      ∀ i j, i < j → (s i).2 ≠ (s j).2 := by
  let ok (r : Closed) (t : Q × V) := t.1 ≤ p.2 ∧ cone (r,t.1) ≤ A t.2
  refine series p.1 ok (fun x y => x.2 ≠ y.2) ?_ ?_
  · intro r l S ct _
    obtain ⟨i,h,out⟩ := Set.not_subset.mp (show ¬ possible (r,p.2) A ⊆ Prod.snd '' S from
      fun k => big r l ((ct.image Prod.snd).mono k))
    obtain ⟨_,⟨t,rfl⟩,k⟩ := cone_dense.2 _ h
    have co : Compatible t (r,p.2) := cone_compat.mp (by
      rw [inf_eq_left.mpr (k.trans inf_le_left)]
      exact cone_pos _)
    obtain ⟨⟨b,q⟩,d,⟨br,qp⟩⟩ := co
    exact ⟨b,br,(q,i),⟨qp,(cone_mono d).trans (k.trans inf_le_right)⟩,
      fun x m e => out ⟨x,m,e⟩⟩
  exact fun r b x l h => ⟨h.1,(cone_mono
    (show (b,x.1) ≤ (r,x.1) from ⟨l,le_rfl⟩)).trans h.2⟩

theorem cross_edge (p : Closed × Q) (A : V → Algebra)
    (large : ∀ r ≤ p.1, ¬ (possible (r,p.2) A).Countable) (n : ℕ) :
    ∃ t ≤ p, ∃ i j, i ≠ j ∧ cone t ≤ A i ⊓ A j ⊓ paint i j n := by
  obtain ⟨u,dec,s,ok,diff⟩ := many p A large
  let f (i) := (s i).2
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (diff _ _ l e).elim
    · exact l
    exact (diff _ _ l e.symm).elim
  have big : ¬ (range f).Countable := by
    intro h
    have k := le_aleph0_iff_set_countable.mpr h
    have sz : #(range f) = ℵ₁ := by
      simpa only [lift_id,size_one] using mk_range_eq_of_injective inj
    rw [sz] at k
    exact aleph0_lt_aleph_one.not_ge k
  let g := Function.extend f (fun i => (s i).1) (fun _ => p.2)
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,ne,q,qi,qj,color⟩ := CohenEdges.cross_edge big g n
  simp only [g,inj.extend_apply] at qi qj
  let t := (u (max i j),q)
  have ti : t ≤ (u i,(s i).1) := ⟨dec (le_max_left i j),qi⟩
  have tj : t ≤ (u j,(s j).1) := ⟨dec (le_max_right i j),qj⟩
  exact ⟨t,ti.trans ⟨(ok i).1,(ok i).2.1⟩,_,_,ne,
    le_inf (le_inf ((cone_mono ti).trans (ok i).2.2) ((cone_mono tj).trans (ok j).2.2))
      ((Product.snd Closed Q).cone_embed.mpr color)⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Easton
