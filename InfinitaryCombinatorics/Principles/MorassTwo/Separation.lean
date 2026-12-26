import InfinitaryCombinatorics.Principles.MorassTwo.Bounded

/-! # Separating two images at one coordinate

Suppose two upper embeddings send x to different lower levels. Every
lower arrow between those levels factors through the entire source
truncation, a bounded embedding, and possibly a final lower arrow.
This is the crossing argument used to attach a terminal row.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c d x y z : X}

open Embedding
namespace Stages
variable (S : Stages M A) {i j k : A}

def Separates (i k : A) (f g : Embedding M (S.θ i) (S.θ k)) (x : X) (l : x < S.θ i) : Prop :=
  ∀ ⦃a b⦄ (e : f.level x = a), g.level x = b → a < b →
    ∀ ⦃t : Embedding M a b⦄, Across t →
    ∃ y, ∃ p : Embedding M (S.θ i) y, S.Bounded i k p ∧
      ∃ s : Embedding M x (S.θ i), Across s ∧
        ∃ r : Embedding M y b, Across r ∧ f.cut l.le e ≫ₘ t = s ≫ₘ p ≫ₘ r

theorem fix_cut {F : Set (Embedding M a b)} {u}
    (step : Amalgamation F) (hu : u ∈ F) (l : x < a) (m : u.level x < a) :
    ∃ e : u.level x = x, u.cut l.le e = refl M x := by
  obtain ⟨hl,hp,ht⟩ := step.fixed hu l m
  exact ⟨hl x le_rfl,u.cut_eq_refl _ _ hl hp ht⟩

theorem step_separates (step : LastBefore i k) {f g} (hf : f ∈ S.F i k)
    (hg : g ∈ S.F i k) (l : x < S.θ i) : S.Separates i k f g x l := by
  intro a b e w ab t m
  have h := S.successor step
  have low : f.level x < S.θ i := by
    by_contra! p
    have q := p.trans ((e.trans_lt ab).trans_eq w.symm).le
    obtain ⟨u,_,_,m⟩ := h
    rw [m] at hf hg
    rcases mem_insert_iff.mp hf with rfl|⟨v,rfl⟩
    · rcases mem_insert_iff.mp hg with rfl|⟨v,rfl⟩
      · exact ab.ne (e.symm.trans w)
      exact l.not_ge (q.trans_eq ((left_fixed _ _ _).level _ l))
    exact l.not_ge (p.trans_eq ((left_fixed _ _ _).level _ l))
  obtain ⟨r,rw⟩ := fix_cut h hf l low
  obtain rfl := r.symm.trans e
  have hi : S.θ i ≤ b := by
    by_contra! p
    exact ab.ne (((h.fixed hg l (w.trans_lt p)).1 _ le_rfl).symm.trans w)
  obtain ⟨s,r,hs,hr,rfl⟩ := m.factor l.le hi
  refine ⟨_,_,S.bounded_step step,s,hs,r,hr,?_⟩
  rw [rw,refl_then,refl_then]

variable [S.Lifting]

theorem carry_separation (ij : i < j) (jk : j < k)
    {p q : Embedding M (S.θ i) (S.θ j)} {u} (hu : u ∈ S.F j k)
    (l : x < S.θ i) (ih : S.Separates i j p q x l)
    (e : (p ≫ₘ u).level x = a) (w : (q ≫ₘ u).level x = b) (ab : a < b)
    (t : Arrow M) (s : t.src = a) (d : t.dst = b) (cov : u.Covers (.arrow t)) :
    ∃ y, ∃ b' : Embedding M (S.θ i) y, S.Bounded i k b' ∧
      ∃ r : Embedding M x (S.θ i), Across r ∧
        ∃ v : Embedding M y b, Across v ∧ (p ≫ₘ u).cut l.le e ≫ₘ left t s d = r ≫ₘ b' ≫ₘ v := by
  have ex := (p.then_level u l.le).symm.trans e
  have wx := (q.then_level u l.le).symm.trans w
  have lo := (p.lt l).le
  have hi := (q.lt l).le
  have lt : p.level x < q.level x := by
    apply lt_of_not_ge
    intro h
    exact ab.not_ge (wx.symm.trans_le ((u.strict.monotoneOn hi lo h).trans_eq ex))
  obtain ⟨v,hv,c⟩ := slide_of_image lo hi ex wx t s d cov
  obtain ⟨y,h,m,r,hr,o,ho,lift⟩ := ih rfl rfl lt hv
  obtain ⟨o',a',move⟩ := ho.carry u m.lt.le hi rfl wx
  refine ⟨_,_,m.map ij jk hu rfl,r,hr,o',a',?_⟩
  rw [← p.cut_then u l.le rfl lo ex,assoc,c,← assoc,lift,assoc,assoc,move,assoc]

def SeparatesAt (k : A) : Prop :=
  ∀ {i f g x}, i < k → f ∈ S.F i k → g ∈ S.F i k →
    ∀ l : x < S.θ i, S.Separates i k f g x l

theorem separates_step (k : A) (ih : ∀ j, j < k → S.SeparatesAt j) :
    S.SeparatesAt k := by
  intro i f g x ik hf hg l
  by_cases lim : ∃ j, LastBefore j k
  · obtain ⟨j,step⟩ := lim
    rcases (step.2 i ik).eq_or_lt with rfl|ij
    · exact S.step_separates step hf hg l
    obtain ⟨p,hp,u,hu,rfl⟩ := S.factor ij step.1 hf
    obtain ⟨q,hq,v,hv,rfl⟩ := S.factor ij step.1 hg
    have lower := ih j step.1 ij hp hq l
    have h := S.successor step
    intro a b e w ab t m
    have ex := (p.then_level u l.le).symm.trans e
    have wx := (q.then_level v l.le).symm.trans w
    rcases lt_or_ge a (S.θ j) with low|high
    · obtain ⟨r,cr⟩ := fix_cut h hu (p.lt l) (ex.trans_lt low)
      have pa := r.symm.trans ex
      have cut : (p ≫ₘ u).cut l.le e = p.cut l.le pa := by
        obtain rfl := pa
        rw [← p.cut_then u l.le rfl (p.lt l).le r,cr,then_refl]
      rw [cut]
      rcases lt_or_ge b (S.θ j) with low'|high'
      · have qb := ((h.fixed hv (q.lt l) (wx.trans_lt low')).1 _ le_rfl).symm.trans wx
        obtain ⟨y,b',z,r',hr,t',ht,m'⟩ := lower pa qb ab m
        exact ⟨y,b',z.raise ij step,r',hr,t',ht,m'⟩
      obtain ⟨s,t',hs,ht,rfl⟩ := m.factor low.le high'
      obtain ⟨r',hr,b',z,m'⟩ := S.lift_at ij hp l pa hs
      refine ⟨_,_,(S.bounded_step step).pre ij step.1 z,r',hr,t',ht,?_⟩
      rw [← assoc,m',assoc,then_refl]
    have high' := high.trans ab.le
    obtain ⟨r,o,hr,z⟩ := h
    rw [z] at hu hv
    rcases mem_insert_iff.mp hu with ur|⟨s,rfl⟩
    · subst u
      rcases mem_insert_iff.mp hv with vr|⟨s,rfl⟩
      · subst v
        have op : o ≤ p.level x := by
          by_contra! d
          exact (p.lt l).not_ge (high.trans_eq (ex.symm.trans (hr.fixed.level _ d)))
        have pq : p.level x < q.level x := by
          apply lt_of_not_ge
          intro m
          exact ab.not_ge (wx.symm.trans_le
            ((r.strict.monotoneOn (q.lt l).le (p.lt l).le m).trans_eq ex))
        obtain ⟨s,rs,rd,rfl⟩ := m.strict ab
        obtain ⟨t',m',c⟩ := hr.full _ _ op pq (q.lt l).le
          (show s ∈ Arrow.fibre M (r.level (p.level x)) (r.level (q.level x)) from
            ⟨rs.trans ex.symm,rd.trans wx.symm⟩)
        exact S.carry_separation ij step.1 (z.symm ▸ hu) l lower e w ab s rs rd
          ⟨t',m'.2.trans_le (q.lt l).le,c⟩
      exact ((q.lt l).not_ge (high'.trans_eq
        (wx.symm.trans ((left_fixed _ _ _).level _ (q.lt l))))).elim
    exact ((p.lt l).not_ge (high.trans_eq
      (ex.symm.trans ((left_fixed _ _ _).level _ (p.lt l))))).elim
  intro a b e w ab t m
  obtain ⟨s,rs,rd,rfl⟩ := m.strict ab
  obtain ⟨j,ij,jk,u,hu,p,hp,q,hq,rfl,rfl⟩ := S.directed ik lim hf hg
  have bk := w.symm.trans_lt ((q ≫ₘ u).lt l)
  obtain ⟨n,jn,nk,r,hr,s',hs,rfl,cov⟩ := S.finite_factor jk lim hu
    {.arrow s} (finite_singleton _) (by rintro _ (rfl : _ = _); exact rd.trans_le bk.le)
  revert e w
  rw [← assoc,← assoc]
  intro e w
  have d := ih n nk (ij.trans jn) (S.compose ij jn hp hs) (S.compose ij jn hq hs) l
  exact S.carry_separation (ij.trans jn) nk hr l d e w ab s rs rd (cov _ rfl)

omit [S.Lifting] in
theorem separates [WellFoundedLT A] (k : A) : ∀ {i f g x}, i < k → f ∈ S.F i k →
    g ∈ S.F i k → ∀ l : x < S.θ i, S.Separates i k f g x l :=
  by
    induction k using WellFoundedLT.induction with
    | ind j ih => exact S.separates_step j ih

class Separation : Prop where
  at_stage : ∀ k, S.SeparatesAt k

omit [S.Lifting] in
instance [WellFoundedLT A] : S.Separation := ⟨S.separates⟩

end Stages
end InfinitaryCombinatorics.MorassTwo
