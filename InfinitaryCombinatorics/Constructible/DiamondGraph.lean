import InfinitaryCombinatorics.Constructible.DiamondRows
import InfinitaryCombinatorics.Constructible.InnerGraph

/-! # The graph in the full universe and in its constructible part

The domain of a diamond sequence is the whole ordinal. A single
constructible set codes the entire graph. Membership in L of its
individual rows alone would be insufficient.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
universe u v

open YesMetaZFC.Model.SmallGraph
namespace Universe
variable {θ : Ordinal.{u}} {d : θ.ToType → Set θ.ToType}

def guessSequence (d : θ.ToType → Set θ.ToType) : SG_set.{u} :=
  graph (fun i : θ.ToType => ordinals.point i) (fun i => subset (d i))

theorem subset_code (A : Set θ.ToType) : V.MemberSubset (subset A) (ordinals.val θ) := by
  intro y m
  obtain ⟨i,_,rfl⟩ := (mem_subset _ _).mp m
  exact ordinals.point_mem i

theorem full_subset (A : Set θ.ToType) : ordinals.HasSubset A :=
  ⟨subset A,subset_code A,row_subset A⟩

theorem guess_graph (d : θ.ToType → Set θ.ToType) :
    ∃ P, ordinals.GuessGraph d (guessSequence d) P := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet zf (ordinals.val θ)
  have dom (z) : V.mem z (ordinals.val θ) ↔ ∃ i : θ.ToType, z = ordinals.point i :=
    ⟨ordinals.points,by rintro ⟨i,rfl⟩; exact ordinals.point_mem i⟩
  refine ⟨P,pow,function ordinals.point_inj dom (fun i => (pow _).mpr (subset_code (d i))),?_⟩
  intro i A e
  obtain ⟨j,t,rfl⟩ := (entry (fun i : θ.ToType => ordinals.point i) (fun i => subset (d i)) _ _).mp e
  obtain rfl := ordinals.point_inj t
  exact row_subset _

theorem full_guess_graph (d : θ.ToType → Set θ.ToType) : ordinals.HasGraph d :=
  ⟨_,guess_graph d⟩

theorem full_stationary_iff [NoMaxOrder θ.ToType] (S : Set θ.ToType) :
    Oc_stationary_d (ordinals.val θ) (subset S) ↔ Stationary S := by
  rw [ordinals.stationary_iff (subset_code S),row_subset]
  exact StationaryRelative.full_iff full_subset

theorem full_diamond_iff [NoMaxOrder θ.ToType] (S : Set θ.ToType) :
    Diamond.Exists_d (ordinals.val θ) (subset S) ↔ DiamondOn S := by
  refine (ordinals.diamond_iff (θ := θ) (subset S)).trans ?_
  rw [row_subset]
  exact DiamondRelative.full_iff full_subset full_guess_graph

theorem inner_subset_iff (A : Set θ.ToType) :
    inner.HasSubset A ↔ L_d (M := V) (subset A) := by
  constructor
  · rintro ⟨s,sub,r⟩
    exact row_eq sub r ▸ s.property
  intro h
  let s : L.{u}.Domain := ⟨subset A,h⟩
  exact ⟨s,fun x m => subset_code A x.val m,row_subset A⟩

theorem outer_guess_graph {D P : L.{u}.Domain} (g : inner.GuessGraph d D P) :
    D.val = guessSequence d := by
  apply zf.1.eq_of_same_members
  intro z
  change V.mem z D.val ↔ V.mem z
    (collect fun i : θ.ToType => pair (ordinals.point i) (subset (d i)))
  erw [full,mem_collect]
  constructor
  · rintro ⟨p,m,rfl⟩
    obtain ⟨x,xk,A,_,k⟩ := g.fn.1 p m
    obtain ⟨i,rfl⟩ := inner.points xk
    have e : Rd_entry_d (inner.point i) A D := ⟨p,k,m⟩
    have b := row_eq (g.sub e) (g.read i A e)
    have q := (l_kpair_iff_l (ZF.models_kpi_l zf) p _ _).mp k
    rw [b] at q
    exact ⟨i,kpair_unique_l V zf.1 q (pair_spec _ _)⟩
  rintro ⟨i,rfl⟩
  obtain ⟨A,e⟩ := g.get i
  have b := row_eq (g.sub e) (g.read i A e)
  obtain ⟨p,k,m⟩ := e
  have q := (l_kpair_iff_l (ZF.models_kpi_l zf) p _ _).mp k
  rw [b] at q
  exact ⟨p,m,kpair_unique_l V zf.1 q (pair_spec _ _)⟩

theorem inner_guess_graph {D : L.{u}.Domain} (eq : D.val = guessSequence d) :
    ∃ P, inner.GuessGraph d D P := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet innerZF (inner.val θ)
  obtain ⟨_,g⟩ := guess_graph d
  have up {x y : L.{u}.Domain} (e : Rd_entry_d x y D) :
      Rd_entry_d x.val y.val (guessSequence d) := by
    obtain ⟨p,k,m⟩ := e
    exact ⟨p.val,(l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mp k,
      eq ▸ (show V.mem p.val D.val from m)⟩
  have get (p : L.{u}.Domain) (m : L.mem p D) :
      ∃ x, L.mem x (inner.val θ) ∧ ∃ y, L.mem y P ∧ KPair_d L p x y := by
    have mp : V.mem p.val (guessSequence d) := eq ▸ (show V.mem p.val D.val from m)
    obtain ⟨x,xk,A,_,k⟩ := g.fn.1 _ mp
    obtain ⟨i,rfl⟩ := ordinals.points xk
    let y : L.{u}.Domain := ⟨A,(components p.property k).2⟩
    have sub := g.sub (show Rd_entry_d (ordinals.point i) A (guessSequence d) from ⟨p.val,k,mp⟩)
    exact ⟨inner.point i,inner.point_mem i,y,(pow _).mpr (fun z h => sub z.val h),
      (l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mpr k⟩
  refine ⟨P,pow,⟨get,?_,?_⟩,?_⟩
  · intro x m
    obtain ⟨i,rfl⟩ := inner.points m
    obtain ⟨_,p,k,mp⟩ := g.get i
    obtain ⟨z,zd,t⟩ := (full D p).mp (by rwa [eq])
    obtain ⟨a,_,y,yp,q⟩ := get _ zd
    have k' := (l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mp q
    rw [t] at k'
    have ax : a = inner.point i := Subtype.ext (kpair_injective_l V k' k).1
    subst a
    exact ⟨y,yp,z,q,zd⟩
  · exact fun _ _ _ _ _ _ e f => Subtype.ext (Transitions.value_unique g.fn (up e) (up f))
  exact fun i y e => g.read i y.val (up e)

theorem inner_guess_iff (d : θ.ToType → Set θ.ToType) :
    inner.HasGraph d ↔ L_d (M := V) (guessSequence d) := by
  constructor
  · rintro ⟨D,_,g⟩
    exact outer_guess_graph g ▸ D.property
  intro h
  let D : L.{u}.Domain := ⟨guessSequence d,h⟩
  exact ⟨D,inner_guess_graph (D := D) (d := d) rfl⟩

end Universe

end InfinitaryCombinatorics.Constructible
