import Formalizations.CHBracket.ClauseSelection
import Formalizations.CHBracket.ClauseReading

/-!
# Interpreting the clauses on the two sides of reflection
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open Axiomatization
variable {F β : M.Domain}
open Palette Cuts.Reflection
variable {N K : M.Domain} {D X' : t.T.M₀.X.Domain}
    {Z : A.N.Domain}
variable {f : t.T.M₀.X.Domain} (n : M.mem N A.length) (hb : M.mem β A.length)
  (u : Reads (t := t) Z N β f)
  (lo : Index_d (S := M) A.length t.T.ground.B t.T.ground.R N d β f.val X'.val
    t.table.A.val D.val)
  (hi : Index_d (S := M) t.T.κ₁ t.T.first.B t.T.first.R N d β (t.T.A.j f).val
    (t.T.A.j X').val t.table.first (t.T.A.j D).val)

include n u lo in
theorem result (s : A.N.MemberSubset H (A.e N)) (m : M.mem j A.length)
    (a : Accepts_d (S := A.N) P.G (A.e D.val) (A.e j) H) :
    Succeeds_d (pairing A.map.zfc) P.G Z (A.e N) (A.e d) (A.e X'.val) c (A.e j) H := by
  intro r h
  obtain ⟨r',k,rfl⟩ := (A.map.full _ _).mp (s r h)
  obtain ⟨p,y,e⟩ := (P.accepts D s).mp a _ h
  obtain ⟨l,v,i,o,a,w,q,z,hq,tq,pq,⟨x,x',px,g⟩,q',j',pq',l'⟩ :=
    (lo _ m _ k _ (t.gen.proper _ y).1).mp e
  have gq : t.G q := t.gen.upward _ _ y hq pq
  have gx := t.gen.upward _ _ y x' px
  have gc := t.gen.upward _ _ y j' pq'
  exact ⟨_,A.mem_iff.mpr v,_,A.mem_iff.mpr o,_,A.mem_iff.mpr w,
    (u _ _ _ _ k v o w).mpr ⟨q,z,gq,tq⟩,⟨_,P.filter.read.mpr gx,A.cell_iff.mp g⟩,
    (t.recovers i j a (t.T.W.ord.transitive _ n _ o) m w).mpr ⟨q',gc,l'⟩⟩

include n hb u hi in
theorem refine_option (h : M.mem r N) (v : P.L.Tail t.G x)
    (z : Alternatives_d (S := A.N) P.Q (A.e t.T.first.R) Z (A.e N) (A.e d)
      (A.e (t.T.A.j X').val) (A.e t.table.first) (A.e A.length) (A.e r) (A.e x)) :
    ∃ p, P.L.Tail t.G p ∧ t.T.first.Le p x ∧
      Cell_d (S := M) (t.T.A.j D).val A.length r r p := by
  obtain ⟨k',a,i',y,l',w,m,⟨c',j,e,o⟩,p,f',s,g⟩ := z
  obtain ⟨k,a',rfl⟩ := (A.map.full _ _).mp a
  obtain ⟨i,y',rfl⟩ := (A.map.full _ _).mp y
  obtain ⟨l,w',rfl⟩ := (A.map.full _ _).mp w
  obtain ⟨q,z,vq,dq⟩ := (u _ _ _ _ h a' y' w').mp m
  obtain ⟨c₁,h₁,rfl⟩ := (P.tail _).mp j
  obtain ⟨c₂,h₂,rfl⟩ := (P.tail _).mp f'
  obtain ⟨p,kp,lx,lq⟩ := P.L.strengthen t.gen v vq
  have l := t.T.W.ord.transitive _ n
  have k := t.T.option_fixed f (l _ h) (l _ a') (l _ y')
    (t.T.W.ord.transitive _ t.table.dk _ w') (t.T.W.ord.transitive _ hb _ z)
  have vp := P.L.one.has kp
  have step {c} (i : P.L.Tail t.G c) (e : Rd_entry_d (A.e x) (A.e c) (A.e t.T.first.R)) :=
    t.T.first.trans vp (P.L.one.has v) (P.L.one.has i) lx (A.entry_iff.mpr e)
  exact ⟨p,kp,lx,(hi _ t.T.move _ h _ vp).mpr ⟨_,a',_,y',_,w',q,z,
    t.T.on_ground (t.gen.proper _ vq).1,k.mp dq,lq,
    ⟨_,P.L.one.has h₁,step h₁ e,A.cell_iff.mpr o⟩,
    ⟨_,P.L.one.has h₂,step h₂ s,A.cell_iff.mpr g⟩⟩⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
