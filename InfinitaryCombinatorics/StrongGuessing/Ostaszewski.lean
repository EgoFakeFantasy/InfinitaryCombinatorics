import InfinitaryCombinatorics.StrongGuessing.Positions

/-! # The Ostaszewski square

Rinot, *The Ostaszewski square, and homogeneous Souslin trees*,
Definition 1.3. In an interval between consecutive points, the
right endpoint must hit the set indexed by the rank of the left
endpoint, and the open interval must meet the prescribed club.
The same square sequence serves all targets and limit order types.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


structure Targets (κ : Cardinal.{u}) (X : Type u) [LinearOrder X] where
  sets : κ.ord.ToType → Set X
  cofinal : ∀ i, IsCofinal (sets i)
  club : Set X
  closed : IsClub club

def Hits (a : Targets κ X) (s : Set X) : Prop :=
  ∀ x y, Step s x y →
    (∀ i : κ.ord.ToType, typein LT.lt i = position s x → y ∈ a.sets i) ∧
      ∃ b ∈ a.club, x < b ∧ b < y

def Realizes (C : X → Set X) (a : Targets κ X) (θ : Ordinal.{u}) : Prop :=
  ∃ z, Limit z ∧ typeLT (C z) = θ ∧ Hits a (C z)

def OstaszewskiRows (κ : Cardinal.{u}) (C : X → Set X) : Prop :=
  SquareRows κ C ∧ ∀ a : Targets κ X, ∀ θ < κ.ord, Order.IsSuccLimit θ → Realizes C a θ

def OstaszewskiSquare (κ : Cardinal.{u}) : Prop :=
  ∃ C : (Order.succ κ).ord.ToType → Set (Order.succ κ).ord.ToType, OstaszewskiRows κ C

variable {a : Targets κ X} {θ : Ordinal.{u}}

theorem Hits.cut (h : Hits a s) (z : X) : Hits a (s ∩ Iio z) := by
  intro x y r
  obtain ⟨f,g⟩ := h x y r.of_cut
  exact ⟨fun i e => f i (e.trans (position_cut _ (mem_Iio.mp r.1.2).le)),g⟩

theorem Hits.realizes (h : Hits a (C z)) (c : CoherentClubs C) (l : Limit z)
    (len : θ ≤ typeLT (C z)) (lim : Order.IsSuccLimit θ) : Realizes C a θ := by
  rcases len.eq_or_lt with e|lt
  · exact ⟨z,l,e.symm,h⟩
  obtain ⟨y,m,r⟩ := position_surj lt
  have ay := acc_of_position (c.1 _ l) m (r.symm ▸ lim)
  refine ⟨y,strictLimitPoints_mono (subset_univ _) ay,?_⟩
  have e := c.2 _ l _ ((c.1 _ l).1 m) ay
  exact ⟨(congrArg (fun T : Set X => typeLT T) e).trans r,e.symm ▸ h.cut y⟩

/-- The two consecutive points at any requested rank below a limit length. -/
theorem Hits.at_rank (h : Hits a s) (r : ClubBelow s z) {i : κ.ord.ToType}
    (l : typein LT.lt i < typeLT s) :
    ∃ x y, Step s x y ∧ position s x = typein LT.lt i ∧
      position s y = Order.succ (typein LT.lt i) ∧ y ∈ a.sets i ∧
      ∃ b ∈ a.club, x < b ∧ b < y := by
  obtain ⟨x,m,e⟩ := position_surj l
  obtain ⟨y,q⟩ := next_step r m
  obtain ⟨t,u⟩ := h _ _ q
  exact ⟨x,y,q,e,q.rank.symm.trans (congrArg Order.succ e),t i e.symm,u⟩

theorem OstaszewskiRows.stationary (h : OstaszewskiRows κ C) (hc : Order.cof X ≠ ℵ₀)
    (a : Targets κ X) (b : θ < κ.ord) (l : Order.IsSuccLimit θ) :
    InfinitaryCombinatorics.Stationary {z | Limit z ∧ typeLT (C z) = θ ∧ Hits a (C z)} := by
  intro D d
  let t : Targets κ X := ⟨a.sets,a.cofinal,a.club ∩ D,a.closed.inter hc d⟩
  obtain ⟨z,k,e,g⟩ := h.2 t θ b l
  have r := h.1.clubs.1 _ k
  have acc : z ∈ StrictLimitPoints D := by
    refine ⟨k.1,?_⟩
    intro v vz
    obtain ⟨x,m,vx,_⟩ := r.2.1.2 _ vz
    obtain ⟨y,q⟩ := next_step r m
    obtain ⟨w,u,xw,wy⟩ := (g _ _ q).2
    exact ⟨w,u.2,vx.trans xw,wy.trans (r.1 q.2.1)⟩
  refine ⟨z,⟨k,e,?_⟩,strictLimitPoints_subset_of_dirSupClosed d.dirSupClosed acc⟩
  intro x y q
  obtain ⟨p,w,u,s⟩ := g _ _ q
  exact ⟨p,w,u.1,s⟩

theorem OstaszewskiSquare.square (h : OstaszewskiSquare κ) : JensenSquare κ := by
  obtain ⟨C,c,_⟩ := h
  exact ⟨C,c.clubs,c.short⟩

end InfinitaryCombinatorics.StrongGuessing
