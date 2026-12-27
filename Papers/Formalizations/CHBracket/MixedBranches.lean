import Formalizations.CHBracket.MixedSplit

/-!
# Two prescribed extensions in the actual quotient

Separation at the first new coordinate survives synchronization of the
roots. Genericity transfers the predensity of the two new branches to
the quotient itself.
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
variable {u v w p₀ q₀ r₀ a₀ b₀ : M.Domain}

theorem join_in_quotient (m : P.L.Tail t.G z) (f : t.T.first.Join x y z) :
    Cuts.Join_d (S := A.N) P.Q (A.e t.T.first.R) (A.e x) (A.e y) (A.e z) := by
  have Z := A.P.z
  have d := ZFC.models_zf_l Z
  let B := t.T.first.B
  let R := t.T.first.R
  obtainₛ X, l := ⟪v ∈ B | rd_entry0_sat_l(v,x,R) ∨ rd_entry0_sat_l(v,y,R)⟫
  refine ⟨⟨A.entry_iff.mp f.1.1,A.entry_iff.mp f.1.2.1,?_,?_⟩,?_⟩
  · intro p hp px py
    obtain ⟨u,hu,rfl⟩ := (P.tail _).mp hp
    exact f.1.2.2.1 _ (P.L.one.has hu) (A.entry_iff.mpr px) (A.entry_iff.mpr py)
  · intro p hp pz
    obtain ⟨u,hu,rfl⟩ := (P.tail _).mp hp
    obtain ⟨v,hv,vu,e⟩ := P.L.one.survives Z t.gen (X := X) hu (by
      intro w hw wu
      obtain ⟨a,ha,aw,b⟩ := f.1.2.2.2 _ hw (t.T.first.trans hw (P.L.one.has hu)
        (P.L.one.has m) wu (A.entry_iff.mpr pz))
      exact ⟨a,ha,aw,(l _).mpr ⟨ha,b⟩⟩)
    exact ⟨A.e v,P.tail.read.mpr hv,A.entry_iff.mp vu,((l _).mp e).2.imp
      A.entry_iff.mp A.entry_iff.mp⟩
  intro p hp xp yp
  obtain ⟨u,hu,rfl⟩ := (P.tail _).mp hp
  exact A.entry_iff.mp (f.2 _ (P.L.one.has hu) (A.entry_iff.mpr xp) (A.entry_iff.mpr yp))

theorem two_extensions (jk : M.mem j t.T.κ₁) (succ : M.SuccessorOf j A.length)
    (f : t.T.first.Flexible A.length j)
    (hr : P.L.Tail t.G r) (hs : P.L.Tail t.G s)
    (ra : t.T.first.Cut j r a) (sb : t.T.first.Cut j s b) (ab : t.T.first.Apart a b)
    (hx : P.L.Tail t.G x) (hy : P.L.Tail t.G y) (xr : t.T.first.Le x r) (ys : t.T.first.Le y s) :
    ∃ p₀ q₀ r₀, P.L.Tail t.G p₀ ∧ P.L.Tail t.G q₀ ∧ P.L.Tail t.G r₀ ∧
      t.T.first.Le p₀ x ∧ t.T.first.Le q₀ y ∧ t.T.first.Join p₀ q₀ r₀ ∧
      Cuts.Join_d (S := A.N) P.Q (A.e t.T.first.R) (A.e p₀) (A.e q₀) (A.e r₀) := by
  obtain ⟨p₀,q₀,u,hp,hq,pu,qu,px,qy⟩ := P.common_root hx hy
  have p' := P.L.one.has hp
  have q' := P.L.one.has hq
  obtain ⟨v,pv⟩ := t.T.first.cut (.inr jk) p'
  obtain ⟨w,qw⟩ := t.T.first.cut (.inr jk) q'
  have r' := P.L.one.has hr
  have s' := P.L.one.has hs
  have va := t.T.first.mono p' r' (t.T.first.trans p' (P.L.one.has hx) r' px xr) pv ra
  have wb := t.T.first.mono q' s' (t.T.first.trans q' (P.L.one.has hy) s' qy ys) qw sb
  have vw := t.T.first.apart_mono ra.1.1 sb.1.1 pv.1.1 qw.1.1 va wb ab
  obtain ⟨r₀,m,_,g,_,_⟩ := P.siblings hp hq jk succ f pu qu pv qw vw
  exact ⟨p₀,q₀,r₀,hp,hq,m,px,qy,g,P.join_in_quotient m g⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
