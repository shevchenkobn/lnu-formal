method sum_ones(intArray:array<int>) returns(sum:int)
requires intArray.Length > 0
requires forall i:: 0 <= i < intArray.Length ==> intArray[i]==1;
ensures sum == intArray.Length

{
   var k:=0;
   sum:=0;
   ghost var prev_sum:=0;
   ghost var prev_k:=0;
   assert k == 0;
   assert sum == 0;
   
   assert k == sum;
   while(k < intArray.Length)
   invariant sum == prev_sum + 1 || k == 0;
   invariant 0 <= k <= intArray.Length ;
   invariant k == prev_k + 1  || k ==0;
   invariant  sum == k
   {
     prev_sum:=sum;
     prev_k:=k;
     sum:=sum+intArray[k];
     assert sum == prev_sum + intArray[k];
     assert intArray[k] == 1;
     
     k:=k+1;
     assert k == prev_k + 1;
     assert sum == prev_sum + 1;
   }
   assert sum==prev_sum+1;
   assert k == intArray.Length;
   return sum;   
}


method Main() {
  var arr := new int[3];
   arr[0]:=1;
   arr[1]:=1;
   arr[2]:=1;
   var sum:=sum_ones(arr);
   print(sum);
}
