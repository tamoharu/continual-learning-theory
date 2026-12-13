import ContinualLearning.PredictionCode
import ContinualLearning.Names
namespace ContinualLearning.ER
open Prediction
open scoped Classical
noncomputable section
variable {n : ℕ} {Ω Ξ G S : Type} [Fintype Ω] [Fintype Ξ]

abbrev Read (S G : Type) (n : ℕ) := S → Table (Fin n) G → Fin n → Fin n → G
abbrev Write (S G : Type) (n : ℕ) := Table (Fin n) G → S

def mask [Group G] (B : Net n) (f : Fin n → Fin n → G) : Table (Fin n) G :=
  (B, fun i j => if B.Adj i j then f i j else 1)

def rewardOf [Group G] (B : Net n) (dec : Read S G n) (s : S) (f : Fin n → Fin n → G) :=
  pairMean (fun i j => if f i j = dec s (mask B f) i j then (1:ℝ) else 0)

def test [Group G] [Fintype G] (enc : Write S G n) (dec : Read S G n)
    (A B : Net n) : ℝ :=
  pairMean (score (fun i j h => dec (enc (transcript A h)) (transcript B h) i j))

def success [Group G] [Fintype G] (A : Ω → Net n) (μ : Ω → ℝ)
    (B : Ξ → Net n) (ν : Ξ → ℝ) (enc : Write S G n) (dec : Read S G n) : ℝ :=
  avg B ν fun b => avg A μ fun a => test enc dec a b

def level (g : ℕ) (x : ℝ) := 1/(g:ℝ) + (1-1/(g:ℝ))*x
def links (A : Ω → Net n) (μ : Ω → ℝ) :=
  avg A μ (fun g => pairMean (linked g))

end
end ContinualLearning.ER
