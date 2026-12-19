import MorassArrows

/-! # Common images determine prefixes

At a successor factor through the predecessor. At a limit use the
common arrow from P4. The induction below is *internal* even for a
ground with externally ill-founded ordinals.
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

theoremₛ Product_d.read (h : Product_d f g t) (p : Arrow_d u v f)
    (q : Arrow_d v w g) (r : Arrow_d u w t) (a : Rd_entry_d x z t) :
    ∃ y, Rd_entry_d x y f ∧ Rd_entry_d y z g := by
  obtain ⟨y,b⟩ := p.get (r.fn.bound_l a).1
  obtain ⟨_,c⟩ := q.get (p.fn.bound_l b).2
  exact ⟨y,b,(r.eq (h _ _ _ b c) a) ▸ c⟩

theoremₛ through (p : Arrow_d u v f) (p' : Arrow_d u v f')
    (q : Arrow_d v w g) (q' : Arrow_d v w g')
    (r : Arrow_d u w h) (r' : Arrow_d u w h')
    (a : Product_d f g h) (b : Product_d f' g' h')
    (first : ∀ x y z, Rd_entry_d x z f → Rd_entry_d y z f' → Together_d f f' x y)
    (last : ∀ x y z, Rd_entry_d x z g → Rd_entry_d y z g' → Together_d g g' x y)
    (xz : Rd_entry_d x z h) (yz : Rd_entry_d y z h') : Together_d h h' x y := by
  obtain ⟨m,xm,mz⟩ := a.read p q r xz
  obtain ⟨n,yn,nz⟩ := b.read p' q' r' yz
  obtain ⟨rfl,tail⟩ := last _ _ _ mz nz
  obtain ⟨e,head⟩ := first _ _ _ xm yn
  refine ⟨e,fun t tx l tl => ?_⟩
  obtain ⟨s,ts,sl⟩ := a.read p q r tl
  exact b _ _ _ (head _ tx _ ts) (tail _ ((p.strict ts xm).mp tx) _ sl)

set_predicate Rigid_d / rigid_m (D j) in M :=
  ⟪∀ w A, Cell_d(D,j,w,A) → ∀ i ∈ j, Agree_d(i,A)⟫

theoremₛ Diagram_d.progress (d : Diagram_d D h) (Z : M.Models ZF) (ho : M.IsOrdinal h)
    (jh : M.mem j h) (ih : ∀ k, M.mem k j → Rigid_d D k) : Rigid_d D j := by
  intro w A c i ij
  have o := ho.mem jh
  have ih' := ho.transitive _ jh _ ij
  obtain ⟨u,C,a⟩ := d.1.cell ih'
  have r := d.row jh c
  intro f g x y z mf mg xz yz
  have joinAt (k v B p q s t) (ik : M.mem i k) (kj : M.mem k j)
      (b : Cell_d D k v B) (ip : Rd_entry_d i p B) (iq : Rd_entry_d i q B)
      (ks : Rd_entry_d k s A) (kt : Rd_entry_d k t A)
      (pf : Product_d p s f) (qg : Product_d q t g)
      (l : ∀ x y z, Rd_entry_d x z s → Rd_entry_d y z t → Together_d s t x y) :
      Together_d f g x y := by
    have rk := d.row (ho.transitive _ jh _ kj) b
    exact through (rk.map ik a ip) (rk.map ik a iq) (r.map kj b ks) (r.map kj b kt) (r.map ij a mf) (r.map ij a mg)
      pf qg (fun _ _ _ => ih k kj v B b i ik _ _ _ _ _ ip iq) l xz yz
  rcases limit_or_next Z o ij with lim|⟨k,s⟩
  · obtain ⟨k,kj,ik,v,B,t,p,q,b,kt,ip,iq,pf,qg⟩ := r.directed lim ij mf mg
    have vo := (d.row (ho.transitive _ jh _ kj) b).1
    exact joinAt _ _ _ _ _ _ _ ik kj b ip iq kt kt pf qg
      (fun _ _ _ => (r.map kj b kt).same Z vo)
  have kj := s.predecessor_mem
  obtain ⟨v,B,b⟩ := d.1.cell (ho.transitive _ jh _ kj)
  have ag := (r.fork s b).agree Z (d.row (ho.transitive _ jh _ kj) b).1
    (fun _ => r.map kj b)
  rcases pred_cases Z s ij with rfl|ik
  · exact ag _ _ _ _ _ mf mg xz yz
  have factor := (r.triangle ik kj b).2
  obtain ⟨p,t,ip,kt,pf⟩ := factor f mf
  obtain ⟨q,l,iq,kl,qg⟩ := factor g mg
  exact joinAt _ _ _ _ _ _ _ ik kj b ip iq kt kl pf qg
    (fun _ _ _ => ag _ _ _ _ _ kt kl)

theoremₛ Diagram_d.rigid (d : Diagram_d D h) (Z : M.Models ZF) (ho : M.IsOrdinal h)
    (jh : M.mem j h) : Rigid_d D j := by
  obtainₛ S, read := ⟪i ∈ h | ¬ Rigid_d(D,i)⟫
  apply Classical.byContradiction
  intro n
  obtain ⟨i,m,a⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨j,(read j).mpr ⟨jh,n⟩⟩
  obtain ⟨b,e⟩ := (read i).mp m
  exact e (d.progress Z ho b fun k ki => Classical.byContradiction fun l =>
    a _ ((read k).mpr ⟨ho.transitive _ b _ ki,l⟩) ki)

theoremₛ Diagram_d.agree (d : Diagram_d D h) (Z : M.Models ZF) (ho : M.IsOrdinal h)
    (jh : M.mem j h) (a : Cell_d D j w A) (ij : M.mem i j)
    (mf : Rd_entry_d i f A) (mg : Rd_entry_d i g A)
    (xz : Rd_entry_d x z f) (yz : Rd_entry_d y z g) :
    Together_d f g x y :=
  d.rigid Z ho jh _ _ a _ ij _ _ _ _ _ mf mg xz yz

end InfinitaryCombinatorics.Jensen.Morass
